import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear maps out of the skein module

The classes of links span the skein module and satisfy the two skein relations, and a function
of links that respects isotopy and both relations extends to a linear map.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace SkeinModule

variable {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

lemma mk_eq_mk_of_isIsotopic {L L' : FramedLink I M} (h : L.IsIsotopic L') :
    mk o R A L = mk o R A L' := by
  rw [mk, mk, show LinkClass.mk L = LinkClass.mk L' from Quotient.sound h]

lemma mk_kauffmanTriple {L LA LB : FramedLink I M} (h : Skein.IsKauffmanTriple o L LA LB) :
    mk o R A L = (A : R) • mk o R A LA + (↑A⁻¹ : R) • mk o R A LB := by
  rw [mk, mk, mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Finsupp.smul_single',
    Finsupp.smul_single', mul_one, mul_one, ← sub_sub]
  exact Submodule.subset_span (.inl ⟨L, LA, LB, h, rfl⟩)

lemma mk_trivialCircleExtension {L L' : FramedLink I M}
    (h : Skein.IsTrivialCircleExtension o L L') :
    mk o R A L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • mk o R A L := by
  rw [mk, mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, neg_smul, sub_neg_eq_add,
    Finsupp.smul_single', mul_one]
  exact Submodule.subset_span (.inr ⟨L, L', h, rfl⟩)

/-- A linear map out of the skein module is given by a function of framed links that is invariant
under isotopy and satisfies both skein relations. -/
def lift {V : Type*} [AddCommGroup V] [Module R V] (f : FramedLink I M → V)
    (hiso : ∀ L L', FramedLink.IsotopyStep L L' → f L = f L')
    (htriple : ∀ L LA LB, Skein.IsKauffmanTriple o L LA LB →
      f L = (A : R) • f LA + (↑A⁻¹ : R) • f LB)
    (hcircle : ∀ L L', Skein.IsTrivialCircleExtension o L L' →
      f L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • f L) :
    SkeinModule o R A →ₗ[R] V :=
  Submodule.liftQ (Skein.relations o R A)
    (Finsupp.linearCombination R (Quotient.lift f fun L L' h => by
      induction h with
      | rel x y h => exact hiso x y h
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂)) <| by
    rw [Skein.relations, Submodule.span_le]
    rintro x (⟨L, LA, LB, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single]
      change (1 : R) • f L - (A : R) • f LA - (↑A⁻¹ : R) • f LB = 0
      rw [one_smul, htriple L LA LB h]; abel
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single]
      change (1 : R) • f L' + ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • f L = 0
      rw [one_smul, hcircle L L' h, ← add_smul, neg_add_cancel, zero_smul]

lemma lift_mk {V : Type*} [AddCommGroup V] [Module R V] (f : FramedLink I M → V) (h₁ h₂ h₃)
    (L : FramedLink I M) : lift (o := o) (A := A) f h₁ h₂ h₃ (mk o R A L) = f L := by
  rw [lift, mk, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
  rfl

lemma induction_on {P : SkeinModule o R A → Prop} (x : SkeinModule o R A) (h0 : P 0)
    (hmk : ∀ (r : R) L, P (r • mk o R A L)) (hadd : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Skein.relations o R A) x
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd _ _ hf hg
  | single c r =>
    obtain ⟨L, rfl⟩ := Quotient.mk_surjective c
    have e : (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r) : SkeinModule o R A)
        = r • mk o R A L := by
      rw [mk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single', mul_one]
    exact e ▸ hmk r L

/-- Two linear maps out of a skein module are equal if they agree on the classes of links. -/
lemma hom_ext {V : Type*} [AddCommGroup V] [Module R V] {g h : SkeinModule o R A →ₗ[R] V}
    (H : ∀ L, g (mk o R A L) = h (mk o R A L)) : g = h :=
  LinearMap.ext fun x => induction_on (P := fun x => g x = h x) x (by simp)
    (fun r L => by simp [H]) fun a b ha hb => by simp [ha, hb]

end SkeinModule

end Canon
