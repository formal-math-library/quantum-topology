import Canon.Algebra.QuadraticForm.MetricGroup
import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots


universe u

open CategoryTheory MonoidalCategory TensorProduct Topology
open scoped Manifold ComplexConjugate

/-- A presentation of the element `x` of a tensor product as a finite sum of pure tensors. -/
structure TensorProduct.SumRepr (R : Type*) {M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (x : M ⊗[R] N) (ι : Type*) where
  index : Finset ι
  left : ι → M
  right : ι → N
  eq : ∑ i ∈ index, left i ⊗ₜ[R] right i = x

/-- The homeomorphism `f` is isotopic to the identity through elements of the subgroup `S`. -/
def Homeomorph.IsIsotopicToOne {Y : Type*} [TopologicalSpace Y] (S : Subgroup (Y ≃ₜ Y)) (f : S) :
    Prop := ∃ F : unitInterval → (Y ≃ₜ Y),
      Continuous (fun p : unitInterval × Y => F p.1 p.2) ∧ F 0 = 1 ∧ F 1 = f ∧ ∀ t, F t ∈ S

/-- The mapping class group of `Y` for the subgroup `S` of its homeomorphisms: `S` up to isotopy in `S`. -/
abbrev Homeomorph.SubgroupMappingClassGroup {Y : Type*} [TopologicalSpace Y] (S : Subgroup (Y ≃ₜ Y)) :
    Type _ := S ⧸ Subgroup.normalClosure {f | IsIsotopicToOne S f}

/-- `n` disjoint parametrised closed discs in the interior of the surface `Y`. -/
structure DiscConfiguration (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] (n : ℕ) where
  disc : Fin n → Metric.closedBall (0 : ℂ) 1 → Y
  isEmbedding (i : Fin n) : IsEmbedding (disc i)
  disjoint : Pairwise fun i j => Disjoint (Set.range (disc i)) (Set.range (disc j))
  disjoint_boundary (i : Fin n) : Disjoint (Set.range (disc i)) ((𝓡∂ 2).boundary Y)

namespace DiscConfiguration

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] {n : ℕ}

/-- The configuration with no discs. -/
def empty (Y : Type*) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] :
    DiscConfiguration Y 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The homeomorphisms of `Y` that are the identity on the boundary and permute the discs of `D`, each
disc being carried to the next by its parametrisation or by the mirrored one. -/
def homeoSubgroup (D : DiscConfiguration Y n) : Subgroup (Y ≃ₜ Y) where
  carrier := {f | (∀ y ∈ (𝓡∂ 2).boundary Y, f y = y) ∧
    ∃ (p : Equiv.Perm (Fin n)) (δ : Fin n → Bool), ∀ i z,
      f (D.disc i z) = D.disc (p i) (if δ i then ⟨conj (z : ℂ), mem_closedBall_zero_iff.2 <|
        (Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 z.2)⟩ else z)}
  one_mem' := ⟨fun _ _ => rfl, 1, fun _ => false, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, p, δ, hp⟩ ⟨hg, p', δ', hp'⟩
    refine ⟨fun y hy => by simp only [Homeomorph.mul_apply, hg y hy, hf y hy], p * p',
      fun i => xor (δ (p' i)) (δ' i), fun i z => ?_⟩
    simp only [Homeomorph.mul_apply, hp', hp, Equiv.Perm.coe_mul, Function.comp_apply]
    congr 1
    ext1
    split_ifs <;> simp_all only [Subtype.forall, Metric.mem_closedBall, dist_zero_right,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Bool.not_eq_true, Bool.bne_true,
      Bool.bne_false, bne_self_eq_false, Bool.not_false, Bool.false_eq_true,
      not_true_eq_false, not_false_eq_true, ↓reduceIte]
  inv_mem' := by
    rintro f ⟨hf, p, δ, hp⟩
    refine ⟨fun y hy => by
      simpa only [Homeomorph.inv_apply, Homeomorph.symm_apply_apply] using
        (congrArg f.symm (hf y hy)).symm, p⁻¹, fun i => δ (p⁻¹ i), fun i z => ?_⟩
    rw [Homeomorph.inv_apply, Homeomorph.symm_apply_eq, hp, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
    congr 1
    ext1
    split_ifs <;> simp_all only [Subtype.forall, Metric.mem_closedBall, dist_zero_right,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Bool.not_eq_true, not_true_eq_false]

/-- The subgroup `G` of the mapping classes of `Y` with the discs of `D` that become trivial when
the discs are forgotten: the kernel of `M(Y') → M(Y)`, where `Y'` is `Y` without the discs. -/
def forgetKernel (D : DiscConfiguration Y n) :
    Subgroup (Homeomorph.SubgroupMappingClassGroup D.homeoSubgroup) :=
  (QuotientGroup.map _ _ (Subgroup.inclusion (H := D.homeoSubgroup) (K := (empty Y).homeoSubgroup)
    fun _ ⟨hf, _⟩ => ⟨hf, 1, by simp only [IsEmpty.forall_iff, exists_const]⟩) <|
    Subgroup.normalClosure_le_normal fun _ ⟨F, hF, h0, h1, hS⟩ => Subgroup.subset_normalClosure
      ⟨F, hF, h0, h1, fun t => ⟨(hS t).1, 1, by simp only [IsEmpty.forall_iff, exists_const]⟩⟩ :
    Homeomorph.SubgroupMappingClassGroup D.homeoSubgroup →*
      Homeomorph.SubgroupMappingClassGroup (empty Y).homeoSubgroup).ker

/-- The motions of the discs of `D`: the isotopies of `Y`, fixed on the boundary, that start at the
identity and end at a homeomorphism that permutes the discs. They are multiplied at each time. -/
def motionSubgroup (D : DiscConfiguration Y n) : Subgroup (unitInterval → (Y ≃ₜ Y)) where
  carrier := {F | Continuous (fun p : unitInterval × Y => F p.1 p.2) ∧
    Continuous (fun p : unitInterval × Y => (F p.1).symm p.2) ∧
    (∀ t, ∀ y ∈ (𝓡∂ 2).boundary Y, F t y = y) ∧ F 0 = 1 ∧ F 1 ∈ D.homeoSubgroup}
  one_mem' := ⟨continuous_snd, continuous_snd, fun _ _ _ => rfl, rfl, one_mem _⟩
  mul_mem' := fun ⟨h, h', hb, h0, h1⟩ ⟨k, k', kb, k0, k1⟩ =>
    ⟨h.comp (continuous_fst.prodMk k), k'.comp (continuous_fst.prodMk h'),
      fun t y hy => (congrArg _ (kb t y hy)).trans (hb t y hy),
      (congrArg₂ (· * ·) h0 k0).trans (one_mul 1), mul_mem h1 k1⟩
  inv_mem' := fun {F} ⟨h, h', hb, h0, h1⟩ =>
    ⟨h', h, fun t y hy => (F t).symm_apply_eq.2 (hb t y hy).symm,
      (congrArg (·⁻¹) h0).trans inv_one, inv_mem h1⟩

/-- The motions of the discs of `D` that are homotopic, through motions, to the one at rest. -/
def nullMotionSubgroup (D : DiscConfiguration Y n) : Subgroup D.motionSubgroup where
  carrier := {F | ∃ H : unitInterval → D.motionSubgroup,
    Continuous (fun p : unitInterval × unitInterval × Y => (H p.1).1 p.2.1 p.2.2) ∧
    Continuous (fun p : unitInterval × unitInterval × Y => ((H p.1).1 p.2.1).symm p.2.2) ∧
    H 0 = 1 ∧ H 1 = F}
  one_mem' := ⟨1, continuous_snd.snd, continuous_snd.snd, rfl, rfl⟩
  mul_mem' := fun ⟨H, h, h', h0, h1⟩ ⟨K, k, k', k0, k1⟩ =>
    ⟨H * K, h.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk k)),
      k'.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk h')),
      (congrArg₂ (· * ·) h0 k0).trans (one_mul 1), congrArg₂ (· * ·) h1 k1⟩
  inv_mem' := fun ⟨H, h, h', h0, h1⟩ =>
    ⟨H⁻¹, h', h, (congrArg (·⁻¹) h0).trans inv_one, congrArg (·⁻¹) h1⟩

instance normal_nullMotionSubgroup (D : DiscConfiguration Y n) : D.nullMotionSubgroup.Normal where
  conj_mem := fun F ⟨H, h, h', h0, h1⟩ G => by
    obtain ⟨g, g', -⟩ := G.2
    have e : Continuous fun p : unitInterval × unitInterval × Y => (p.2.1, (G.1 p.2.1).symm p.2.2) :=
      continuous_snd.fst.prodMk (g'.comp continuous_snd)
    exact ⟨fun s => G * H s * G⁻¹,
      g.comp (continuous_snd.fst.prodMk (h.comp (continuous_fst.prodMk e))),
      g.comp (continuous_snd.fst.prodMk (h'.comp (continuous_fst.prodMk e))),
      by simp only [h0, mul_one, mul_inv_cancel], by simp only [h1]⟩

/-- The framed braid group of the surface `Y` on the discs of `D`, which stand for points with a
framing: the motions of the discs up to homotopy. The end of a motion lies in the kernel `G` of
`M(Y') → M(Y)`, `forgetKernel`, and this makes `G` the quotient of the framed braid group by the
loops of homeomorphisms of `Y`.

See more: standard textbooks
Convention: the source identifies the framed braid group with `G`. The two agree when the loops of homeomorphisms of `Y` fixed on the boundary contract, as on a disc; on the plane with one disc the framed braid group has a twist of infinite order, and the square of each element of `G` is trivial. -/
abbrev framedBraidGroup (D : DiscConfiguration Y n) : Type _ :=
  D.motionSubgroup ⧸ D.nullMotionSubgroup

end DiscConfiguration

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The space of the morphisms from `r` to `i ⊗ j ⊗ m`. -/
abbrev TripleFusionSpace (r i j m : C) : Type _ := r ⟶ i ⊗ j ⊗ m

/-- The isomorphism of triple fusion spaces that the braiding of `i` and `j` gives. -/
def tripleFusionBraid (k : Type*) [Semiring k] [Preadditive C] [Linear k C] [BraidedCategory C]
    (r i j m : C) : TripleFusionSpace r i j m ≃ₗ[k] TripleFusionSpace r j i m :=
  Linear.homCongr k (Iso.refl r) ((α_ i j m).symm ≪≫ whiskerRightIso (β_ i j) m ≪≫ α_ j i m)

end CategoryTheory.MonoidalCategory

