import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Change of coefficients in skein modules

A homomorphism of coefficient rings that carries one parameter to another gives a semilinear map
of skein modules that keeps the classes of links and commutes with the maps of embeddings and
with unions. On skein algebras it is a ring homomorphism, which acts on coordinates in bases of classes
of the same links by the homomorphism.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N}
  {R S : Type*} [CommRing R] [CommRing S] {A : Rˣ} {B : Sˣ}
  (f : R →+* S) (h : Units.map (f : R →* S) A = B)

include h in
/-- A homomorphism carrying the first parameter to the second extends to a semilinear map of
skein modules that keeps the classes of links. -/
theorem exists_coeffMap :
    ∃ g : SkeinModule o R A →ₛₗ[f] SkeinModule o S B, ∀ L, g (mk o R A L) = mk o S B L := by
  subst h
  let _ : Module R (SkeinModule o S (Units.map (f : R →* S) A)) := Module.compHom _ f
  have hs : ∀ (r : R) (u : SkeinModule o S (Units.map (f : R →* S) A)), r • u = f r • u :=
    fun _ _ => rfl
  let g : SkeinModule o R A →ₗ[R] SkeinModule o S (Units.map (f : R →* S) A) :=
    lift (mk o S _) (fun L L' hL => mk_eq_mk_of_isIsotopic (.rel _ _ hL))
      (fun L LA LB hL => by
        rw [hs, hs]
        exact mk_kauffmanTriple hL)
      (fun L L' hL => by
        rw [hs, map_neg, map_add, map_pow, map_pow]
        exact mk_trivialCircleExtension hL)
  have hg : ∀ L, g (mk o R A L) = mk o S _ L := lift_mk _ _ _ _
  exact ⟨{ toFun := g, map_add' := g.map_add, map_smul' := fun r u => g.map_smul r u }, hg⟩

/-- The semilinear map of skein modules induced by a homomorphism of coefficient rings. -/
def coeffMap : SkeinModule o R A →ₛₗ[f] SkeinModule o S B := (exists_coeffMap f h).choose

/-- The change of coefficients keeps the classes of links. -/
@[simp] lemma coeffMap_mk (L : FramedLink I M) : coeffMap f h (mk o R A L) = mk o S B L :=
  (exists_coeffMap f h).choose_spec L

/-- The change of coefficients commutes with the maps of embeddings. -/
lemma coeffMap_map {φ : M → N} (hφ : ContMDiff I J ∞ φ) (hinj : Function.Injective φ)
    (ho : IsOrientationPreserving o o' φ) (x : SkeinModule o R A) :
    coeffMap f h (map R A hφ hinj ho x) = map S B hφ hinj ho (coeffMap f h x) := by
  induction x using induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r L => simp only [map_smul, map_smulₛₗ, map_mk, coeffMap_mk]

/-- The change of coefficients commutes with the union with a link outside an embedding. -/
lemma coeffMap_unionMap {φ : M → N} (hφ : ContMDiff I J ∞ φ) (hinj : Function.Injective φ)
    (ho : IsOrientationPreserving o o' φ) (K : FramedLink J N)
    (hK : Disjoint K.image (Set.range φ)) (x : SkeinModule o R A) :
    coeffMap f h (unionMap R A hφ hinj ho K hK x) =
      unionMap S B hφ hinj ho K hK (coeffMap f h x) := by
  induction x using induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r L => simp only [map_smul, map_smulₛₗ, unionMap_mk, coeffMap_mk]

end SkeinModule

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R S : Type*} [CommRing R] [CommRing S] {A : Rˣ} {B : Sˣ}
  (f : R →+* S) (h : Units.map (f : R →* S) A = B)

/-- The semilinear map of skein algebras induced by a homomorphism of coefficient rings. -/
def coeffMap : SkeinAlgebra o R A →ₛₗ[f] SkeinAlgebra o S B :=
  SkeinModule.coeffMap (o := Skein.thickeningOrientation o) f h

/-- The change of coefficients keeps the classes of links. -/
@[simp] lemma coeffMap_mk (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    coeffMap f h (mk o R A L) = mk o S B L :=
  SkeinModule.coeffMap_mk f h L

/-- The change of coefficients keeps the empty link. -/
lemma coeffMap_one : coeffMap f h (1 : SkeinAlgebra o R A) = 1 :=
  (coeffMap_mk f h _).trans rfl

/-- The change of coefficients respects stacking. -/
lemma coeffMap_mul (x y : SkeinAlgebra o R A) :
    coeffMap f h (x * y) = coeffMap f h x * coeffMap f h y := by
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hmk r L =>
  induction y using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
  | hmk s K =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smulₛₗ, mk_mul_mk, coeffMap_mk]

/-- The change of coefficients as a ring homomorphism. -/
def coeffRingHom : SkeinAlgebra o R A →+* SkeinAlgebra o S B where
  toFun := coeffMap f h
  map_one' := coeffMap_one f h
  map_mul' := coeffMap_mul f h
  map_zero' := map_zero _
  map_add' := map_add _

/-- The change of coefficients carries a polynomial in an element to the polynomial with the new
coefficients in the image. -/
lemma coeffMap_aeval (x : SkeinAlgebra o R A) (p : Polynomial R) :
    coeffMap f h (Polynomial.aeval x p) = Polynomial.aeval (coeffMap f h x) (p.map f) := by
  have e : (coeffRingHom (o := o) f h).comp (algebraMap R _) = (algebraMap S _).comp f := by
    refine RingHom.ext fun r => ?_
    show coeffMap f h (algebraMap R (SkeinAlgebra o R A) r) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, coeffMap_one, RingHom.comp_apply,
      Algebra.algebraMap_eq_smul_one]
  show coeffRingHom f h (Polynomial.aeval x p) = _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, e, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

/-- A homomorphism of coefficient rings carrying the parameter to the parameter gives a ring
homomorphism of skein algebras. -/
theorem exists_coefficientHom (o : ManifoldOrientation I F) {R R' : Type*} [CommRing R]
    [CommRing R'] (φ : R →+* R') {A : Rˣ} {A' : R'ˣ} (hA : φ A = A') :
    ∃ g : SkeinAlgebra o R A →+* SkeinAlgebra o R' A',
      (∀ L, g (mk o R A L) = mk o R' A' L) ∧ ∀ (r : R) x, g (r • x) = φ r • g x :=
  have hu : Units.map (φ : R →* R') A = A' := Units.ext hA
  ⟨coeffRingHom φ hu, coeffMap_mk φ hu, fun r x => map_smulₛₗ (coeffMap φ hu) r x⟩

/-- The coordinates of an image in bases of classes of the same links. -/
theorem repr_coefficientHom {R R' : Type*} [CommRing R] [CommRing R'] {φ : R →+* R'} {A : Rˣ}
    {A' : R'ˣ} {f : SkeinAlgebra o R A →+* SkeinAlgebra o R' A'}
    (hmk : ∀ L, f (mk o R A L) = mk o R' A' L) (hsmul : ∀ (r : R) x, f (r • x) = φ r • f x)
    {ι : Type*} {L : ι → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (b : Module.Basis ι R (SkeinAlgebra o R A)) (b' : Module.Basis ι R' (SkeinAlgebra o R' A'))
    (hb : ∀ i, b i = mk o R A (L i)) (hb' : ∀ i, b' i = mk o R' A' (L i))
    (x : SkeinAlgebra o R A) (i : ι) : b'.repr (f x) i = φ (b.repr x i) := by
  classical
  conv_lhs => rw [← b.linearCombination_repr x]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, hsmul, hb, hmk, ← hb',
    map_smul, b'.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero]

end SkeinAlgebra

end Canon

end
