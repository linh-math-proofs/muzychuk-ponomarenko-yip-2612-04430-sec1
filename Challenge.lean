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
