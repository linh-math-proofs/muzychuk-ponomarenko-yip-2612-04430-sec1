# Review guide: Every direction graph is a $CI$-graph with respect to $T \rtimes Z$

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2612.04430](https://arxiv.org/abs/2612.04430)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 146 | `82751a7e2ac3cd0b18ae593bd9af018cd63fcf77fad1cb038461fe5a5e0d8885` |
| [`Defs.lean`](Defs.lean) | 109 | `329039f005e96ba040910a86093ca6133b51e7e2dfe9ed6220c72ec2ca67cf1a` |
| [`comparator.json`](comparator.json) | 15 | `4dcd5ccbac248ac4072f4a8792a19d745dd0f24b120363d2dbbe52821f007b29` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `MPY2612Sec1.main_target`
- **Exported answer/definition(s):** `MPY2612Sec1.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Projectivization.Basic

@[expose] public section

namespace MPY2612Sec1

/-- Projective line `PG(1, F)` over a field `F`, realized as `Projectivization F (F × F)`
(1-dimensional subspaces / nonzero vectors `(dx, dy) ∈ F² \ {0}` modulo `Fˣ`-scaling, matching
`arXiv:2612.04430v1`, Section 2.1, `dir(α, α') = (x - x' : y - y') ∈ PG(1, F)`). -/
abbrev PG1 (F : Type*) [_hF : Field F] : Type _ :=
  Projectivization F (F × F)

/-- Direction graph `X(F, D)` (`arXiv:2612.04430v1`, Definition 1.1 & Section 2.1, PDF pp. 1, 4):
vertex set `F × F`, with distinct vertices `u, v` adjacent iff `u - v ≠ 0` has projective
direction `Projectivization.mk F (u - v) h ∈ D`. -/
def directionGraph (F : Type*) [_hF : Field F] (D : Set (PG1 F)) : SimpleGraph (F × F) where
  Adj u v := ∃ (hne : u - v ≠ 0), Projectivization.mk F (u - v) hne ∈ D
  symm :=
    ⟨fun u v h =>
      Exists.elim h (fun hne hd =>
        let hne' : v - u ≠ 0 := fun hvu => hne (neg_eq_zero.mp ((neg_sub u v).trans hvu))
        have heq : Projectivization.mk F (v - u) hne' = Projectivization.mk F (u - v) hne :=
          (Projectivization.mk_eq_mk_iff F (v - u) (u - v) hne' hne).mpr
            ⟨-1,
              (Units.smul_def (-1 : Fˣ) (u - v)).trans
                ((neg_one_smul F (u - v)).trans (neg_sub u v))⟩
        ⟨hne', Eq.mp (congrArg (fun p => p ∈ D) heq.symm) hd⟩)⟩
  loopless := ⟨fun u h => Exists.elim h (fun hne _ => hne (sub_self u))⟩

/-- Affine homothety `x ↦ c • x + b` on `F × F` for `c ∈ Fˣ` and `b ∈ F × F` (combining nonzero
scalar multiplication in `Z ≤ GL(2, F)` with translation in `T`). -/
def affHomothety {F : Type*} [_hF : Field F] (c : Fˣ) (b : F × F) : Equiv.Perm (F × F) where
  toFun x := (c : F) • x + b
  invFun y := (↑c⁻¹ : F) • (y - b)
  left_inv x :=
    (congrArg (fun z : F × F => (↑c⁻¹ : F) • z) (add_sub_cancel_right ((c : F) • x) b)).trans
      ((smul_smul (↑c⁻¹ : F) (c : F) x).trans
        ((congrArg (fun r : F => r • x) c.inv_mul).trans (one_smul F x)))
  right_inv y :=
    (congrArg (fun z : F × F => z + b)
      ((smul_smul (c : F) (↑c⁻¹ : F) (y - b)).trans
        ((congrArg (fun r : F => r • (y - b)) c.mul_inv).trans (one_smul F (y - b))))).trans
      (sub_add_cancel y b)

/-- The group `G = T ⋊ Z ≤ AGL(2, F)` (`arXiv:2612.04430v1`, Section 1, PDF p. 2), where `T` is
the translation group of `F²` and `Z` is the subgroup of nonzero scalar matrices of `GL(2, F)`. -/
def translationScalarGroup (F : Type*) [_hF : Field F] : Subgroup (Equiv.Perm (F × F)) where
  carrier := {σ : Equiv.Perm (F × F) | ∃ (c : Fˣ) (b : F × F), σ = affHomothety c b}
  one_mem' :=
    ⟨1, 0,
      Equiv.ext (fun x =>
        ((congrArg (fun z : F × F => z + 0) (one_smul F x)).trans (add_zero x)).symm)⟩
  mul_mem' := @fun σ₁ σ₂ h₁ h₂ =>
    Exists.elim h₁ (fun c₁ hb₁ =>
      Exists.elim hb₁ (fun b₁ heq₁ =>
        Exists.elim h₂ (fun c₂ hb₂ =>
          Exists.elim hb₂ (fun b₂ heq₂ =>
            ⟨c₁ * c₂, (c₁ : F) • b₂ + b₁,
              Equiv.ext (fun x =>
                (congrArg (fun f : Equiv.Perm (F × F) => f (σ₂ x)) heq₁).trans
                  ((congrArg (affHomothety c₁ b₁)
                    (congrArg (fun g : Equiv.Perm (F × F) => g x) heq₂)).trans
                    ((congrArg (fun z : F × F => z + b₁)
                      ((smul_add (c₁ : F) ((c₂ : F) • x) b₂).trans
                        (congrArg (fun w : F × F => w + (c₁ : F) • b₂)
                          (smul_smul (c₁ : F) (c₂ : F) x)))).trans
                      (add_assoc (((c₁ : F) * (c₂ : F)) • x) ((c₁ : F) • b₂) b₁))))⟩))))
  inv_mem' := @fun σ hσ =>
    Exists.elim hσ (fun c hb =>
      Exists.elim hb (fun b heq =>
        ⟨c⁻¹, -((↑c⁻¹ : F) • b),
          Equiv.ext (fun y =>
            (congrArg (fun f : Equiv.Perm (F × F) => f⁻¹ y) heq).trans
              ((smul_sub (↑c⁻¹ : F) y b).trans
                (sub_eq_add_neg ((↑c⁻¹ : F) • y) ((↑c⁻¹ : F) • b))))⟩))

/-- A simple graph `X` on `Ω` is `G`-invariant (`G ≤ Sym(Ω)`) if every `σ ∈ G` preserves `X`
(i.e. the image `X.comap σ.symm` of `X` under `σ` equals `X`). -/
def IsGInvariant {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) (X : SimpleGraph Ω) : Prop :=
  ∀ (σ : Equiv.Perm Ω), σ ∈ G → X.comap σ.symm = X

/-- Definition 1.2 (`arXiv:2612.04430v1`, PDF p. 2): for `G ≤ Sym(Ω)`, a `G`-invariant graph `X`
on `Ω` is a `CI`-graph with respect to `G` if `X` is `G`-invariant and every `G`-invariant graph
`X'` on `Ω` isomorphic to `X` is the image `X.comap g.symm` of `X` under some element `g` of the
normalizer `N_{Sym(Ω)}(G)`. -/
def IsCIGraph {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) (X : SimpleGraph Ω) : Prop :=
  IsGInvariant G X ∧
    ∀ (X' : SimpleGraph Ω),
      IsGInvariant G X' →
      Nonempty (X ≃g X') →
      ∃ (g : Equiv.Perm Ω),
        g ∈ Subgroup.normalizer (G : Set (Equiv.Perm Ω)) ∧ X' = X.comap g.symm

/-- Open question in Section 1 (preceding Theorem 1.3, PDF p. 2) of Muzychuk, Ponomarenko, and Yip
(*"On isomorphism testing of strongly regular direction graphs"*, `arXiv:2612.04430v1`):
whether every direction graph `X(F, D)` over a finite field `F` is a `CI`-graph with respect to
`G = T ⋊ Z`. -/
def EveryDirectionGraphIsCI : Prop :=
  ∀ (F : Type) [_hF : Field F] [_hFin : Fintype F] (D : Set (PG1 F)),
    IsCIGraph (translationScalarGroup F) (directionGraph F D)

/-- Anchor 1 (`arXiv:2612.04430v1`, Section 1, PDF pp. 2–3): the `G`-invariant simple graphs on
`F × F` (`G = T ⋊ Z`) are precisely the direction graphs `X(F, D)` (`D ⊆ PG(1, F)`). -/
theorem sanity_g_invariant_iff_directionGraph (F : Type) [Field F] (X : SimpleGraph (F × F)) :
    IsGInvariant (translationScalarGroup F) X ↔ ∃ D : Set (PG1 F), X = directionGraph F D := by
  sorry

/-- Anchor 2 (`arXiv:2612.04430v1`, Section 1 & Section 2.2, PDF pp. 1, 3, 5): empty (`m = 0`) and
full (`m = q + 1`) direction sets give `⊥` and `⊤`, complementing `D` complements `X(F, D)`, and the
`CI`-property with respect to `G = T ⋊ Z` is preserved under complementation. -/
theorem sanity_empty_univ_complement_ci (F : Type) [Field F] (D : Set (PG1 F)) :
    directionGraph F ∅ = ⊥ ∧
      directionGraph F Set.univ = ⊤ ∧
      directionGraph F Dᶜ = (directionGraph F D)ᶜ ∧
      (IsCIGraph (translationScalarGroup F) (directionGraph F D) ↔
        IsCIGraph (translationScalarGroup F) (directionGraph F Dᶜ)) := by
  sorry

/-- Anchor 3 (`arXiv:2612.04430v1`, Section 1, PDF p. 1, case `m = |D| = 1`): every single-direction
graph `X(F, {d})` over any finite field `F` is a `CI`-graph with respect to `G = T ⋊ Z` (even
though for `q ≥ 3` its full automorphism group `S_q ≀ S_q` is strictly larger than `AΓL(2, F)`). -/
theorem sanity_single_direction_ci (F : Type) [Field F] [Fintype F] (d : PG1 F) :
    IsCIGraph (translationScalarGroup F) (directionGraph F {d}) := by
  sorry

/-- Anchor 4 (`arXiv:2612.04430v1`, Section 1 & Remark 4.3, PDF pp. 2, 10, `F = F_2`): over the
field `ZMod 2` (`q = 2`, `n = 4`), every direction graph `X(F_2, D)` is a `CI`-graph with respect
to `G = T ⋊ Z`. -/
theorem sanity_f2_every_directionGraph_ci (D : Set (PG1 (ZMod 2))) :
    IsCIGraph (translationScalarGroup (ZMod 2)) (directionGraph (ZMod 2) D) := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then EveryDirectionGraphIsCI else ¬ EveryDirectionGraphIsCI := by
  sorry

end MPY2612Sec1
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).
- **Statement divergences from source paper:** None.

## 3. Proof architecture and module map

Total Lean source: **14 modules** (**10,386 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 146 | `PG1` (L17), `directionGraph` (L23), `affHomothety` (L39), `translationScalarGroup` (L54), `IsGInvariant` (L86), `IsCIGraph` (L93), +7 more |
| [`Defs.lean`](Defs.lean) | 109 | `PG1` (L17), `directionGraph` (L23), `affHomothety` (L39), `translationScalarGroup` (L54), `IsGInvariant` (L86), `IsCIGraph` (L93), +1 more |
| [`ModAffineness.lean`](ModAffineness.lean) | 1337 | `mem_submodule_iff_mk_eq` (L13), `submodule_eq_insert_connSet` (L26), `ncard_dir_submodule` (L37), `dir_submodule_injective` (L45), `dir_submodule_inf_eq_bot` (L55), `dir_submodule_sup_eq_top` (L65), +19 more |
| [`ModBasics.lean`](ModBasics.lean) | 675 | `connSet` (L17), `mem_connSet` (L21), `zero_not_mem_connSet` (L25), `ne_zero_of_mem_connSet` (L29), `directionGraph_adj_iff_mem_connSet` (L33), `directionGraph_adj_zero_iff` (L38), +42 more |
| [`ModCase64.lean`](ModCase64.lean) | 1006 | `case64_semilinear` (L671) |
| [`ModDirDefs.lean`](ModDirDefs.lean) | 589 | Directions Determined by Functions over Finite Fields: Definitions and Basic API — `directionSet` (L55), `directionSet_def` (L59), `mem_directionSet` (L64), `mem_directionSet_iff_exists_eq` (L69), `notMem_directionSet_iff_injective` (L78), `directionSet_nonempty` (L90), +39 more |
| [`ModDirLinearized.lean`](ModDirLinearized.lean) | 1032 | Linearized Projection and Uniform Line Sizes for the Finite-Field Direction Theorem — `upper_bound_of_one_lt_pow` (L69), `case_s_eq_one_bound` (L120), `uniform_lineIntersectionCount_of_one_lt_pow` (L476), `exists_dir_exact_lineSize_and_lower_bound` (L529), `exists_linearized_image_poly` (L656) |
| [`ModDirRedei.lean`](ModDirRedei.lean) | 997 | Rédei Polynomials, Hasse Derivatives, and Bivariate Factorizations over Finite Fields — `evalY` (L75), `evalY_def` (L79), `evalY_X` (L82), `evalY_C` (L86), `coeff_evalY` (L91), `hasseDeriv_evalY` (L97), +30 more |
| [`ModDirTheorem.lean`](ModDirTheorem.lean) | 465 | The BBBSSz (1999) and Ball (2003) Direction Theorem over Finite Fields — `isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow` (L148), `directionSet_trichotomy` (L403) |
| [`ModQuadratic.lean`](ModQuadratic.lean) | 1563 | `pg1Subfield` (L13), `pInfty_mem_pg1Subfield` (L16), `pZero_mem_pg1Subfield` (L20), `pOne_mem_pg1Subfield` (L24), `ncard_pg1Subfield` (L28), `mem_pg1Subfield_iff` (L37), +17 more |
| [`ModSubfield.lean`](ModSubfield.lean) | 418 | `natCard_eq_ringChar_pow_finrank` (L21), `two_le_natCard_subfield` (L28), `pow_natCard_subfield_eq_self` (L35), `pow_natCard_subfield_sub_one_eq_one` (L46), `card_filter_pow_eq_self_le` (L55), `mem_subfield_iff_pow_natCard_eq_self` (L84), +9 more |
| [`ModSylowRigidity.lean`](ModSylowRigidity.lean) | 1189 | `frobPowEquiv` (L16), `frobPowEquiv_apply` (L29), `twistY` (L34), `twistY_apply` (L42), `twistY_symm_fst` (L47), `twistY_symm_snd` (L52), +7 more |
| [`ModZsigmondy.lean`](ModZsigmondy.lean) | 791 | `natRadical` (L18), `natRadical_ne_zero` (L21), `factorization_natRadical` (L24), `squarefree_natRadical` (L43), `natRadical_dvd_self` (L49), `dvd_natRadical_iff_of_prime` (L60), +59 more |
| [`Solution.lean`](Solution.lean) | 69 | `answer` (L11), `main_target` (L13) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=14 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install galois numpy pynauty`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms MPY2612Sec1.main_target'
```
