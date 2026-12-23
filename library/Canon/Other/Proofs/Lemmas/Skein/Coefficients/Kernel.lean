import Canon.Other.Proofs.Lemmas.Skein.Coefficients.Change
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The kernel of a change of coefficients

A surjection of coefficient rings induces on skein modules a map whose kernel is the multiples
of the kernel of the surjection.
-/

noncomputable section

open scoped Manifold ContDiff Pointwise

namespace Canon

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R S : Type*} [CommRing R] [CommRing S] {A : Rˣ} {B : Sˣ}
  (f : R →+* S) (h : Units.map (f : R →* S) A = B)

include h in
/-- An element killed by a surjective change of coefficients is a combination with coefficients in
the kernel of the map of rings. -/
theorem mem_ker_smul_top_of_coeffMap_eq_zero (hf : Function.Surjective f)
    {x : SkeinModule o R A} (hx : coeffMap f h x = 0) :
    x ∈ RingHom.ker f • (⊤ : Submodule R (SkeinModule o R A)) := by
  subst h
  set N := RingHom.ker f • (⊤ : Submodule R (SkeinModule o R A))
  let Q := SkeinModule o R A ⧸ N
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  have key : ∀ (r r' : R) (q : Q), f r = f r' → r • q = r' • q := fun r r' q hr => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← sub_smul]
    exact Submodule.smul_mem_smul (by rw [RingHom.mem_ker, map_sub, hr, sub_self]) trivial
  let _ : Module S Q :=
    { smul := fun a q => s a • q
      one_smul := fun q => (key _ 1 q (by rw [hs, map_one])).trans (one_smul R q)
      mul_smul := fun a b q => (key _ (s a * s b) q (by rw [hs, map_mul, hs, hs])).trans
        (mul_smul _ _ _)
      smul_zero := fun a => smul_zero (s a)
      smul_add := fun a p q => smul_add (s a) p q
      add_smul := fun a b q => (key _ (s a + s b) q (by rw [hs, map_add, hs, hs])).trans
        (add_smul _ _ _)
      zero_smul := fun q => (key _ 0 q (by rw [hs, map_zero])).trans (zero_smul R q) }
  have hsm : ∀ (r : R) (q : Q), f r • q = r • q := fun r q => key _ r q (hs _)
  let m : FramedLink I M → Q :=
    fun L => Submodule.Quotient.mk (mk o R A L)
  let g : SkeinModule o S (Units.map (f : R →* S) A) →ₗ[S] Q :=
    lift m
      (fun L L' hL => congrArg Submodule.Quotient.mk (mk_eq_mk_of_isIsotopic (.rel _ _ hL)))
      (fun L LA LB hL => by
        show m L = f (A : R) • m LA + f (↑A⁻¹ : R) • m LB
        rw [hsm, hsm]
        show Submodule.Quotient.mk (mk o R A L) = _
        rw [show mk o R A L = (A : R) • mk o R A LA + (↑A⁻¹ : R) • mk o R A LB from
          mk_kauffmanTriple hL, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_smul])
      (fun L L' hL => by
        show m L' = -((f (A : R)) ^ 2 + (f (↑A⁻¹ : R)) ^ 2) • m L
        rw [← map_pow, ← map_pow, ← map_add, ← map_neg, hsm]
        show Submodule.Quotient.mk (mk o R A L') = _
        rw [show mk o R A L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • mk o R A L from
          mk_trivialCircleExtension hL, Submodule.Quotient.mk_smul])
  have hg : ∀ y, g (coeffMap f rfl y) = Submodule.Quotient.mk y := fun y => by
    induction y using induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [map_add, map_add, ha, hb, Submodule.Quotient.mk_add]
    | hmk r L =>
      rw [map_smulₛₗ, coeffMap_mk, map_smul, hsm, Submodule.Quotient.mk_smul]
      congr 1
      exact lift_mk _ _ _ _ L
  rw [← Submodule.Quotient.mk_eq_zero, ← hg x, hx, map_zero]

end SkeinModule

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R S : Type*} [CommRing R] [CommRing S] {A : Rˣ} {B : Sˣ}
  (f : R →+* S) (h : Units.map (f : R →* S) A = B)

include h in
/-- An element killed by a surjective change of coefficients is a combination with coefficients in
the kernel of the map of rings. -/
theorem mem_ker_smul_top_of_coeffMap_eq_zero (hf : Function.Surjective f)
    {x : SkeinAlgebra o R A} (hx : coeffMap f h x = 0) :
    x ∈ RingHom.ker f • (⊤ : Submodule R (SkeinAlgebra o R A)) :=
  SkeinModule.mem_ker_smul_top_of_coeffMap_eq_zero (o := Skein.thickeningOrientation o) f h hf hx

end SkeinAlgebra

end Canon

end
