import Canon.RepresentationTheory.QuantumGroup.FusionCategory
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Preadditive.Transfer
import Canon.CategoryTheory.Monoidal.Fusion.Examples.Sanity
import Canon.Lemmas.FurtherNotions.OpenSurface.Isotopy
import Canon.Lemmas.Topology.CircleLog
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace TensorProduct.SumRepr

/-- Lyubashenko's `u₁ = γ(R'') R'` read off any presentation `R = ∑ R'ᵢ ⊗ R''ᵢ`: the Drinfeld
element is `∑ S(R''ᵢ) R'ᵢ`. -/
theorem drinfeldElement_eq_sum {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {R : H ⊗[k] H} {ι : Type*} (r : SumRepr k R ι) :
    HopfAlgebra.drinfeldElement R =
      ∑ i ∈ r.index, HopfAlgebra.antipode k (r.right i) * r.left i := by
  conv_lhs => rw [← r.eq]
  simp [HopfAlgebra.drinfeldElement, map_sum]

/-- Every tensor has a presentation as a finite sum of pure tensors. -/
theorem nonempty {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
    [Module R N] (x : M ⊗[R] N) : Nonempty (SumRepr R x (M × N)) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  exact ⟨⟨s, Prod.fst, Prod.snd, hs.symm⟩⟩

/-- Agreement with Mathlib's Sweedler presentation: a `Coalgebra.Repr` of `a` is a presentation of
`Δ a` with the same left and right factors. -/
theorem nonempty_of_coalgebraRepr {R A ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [CoalgebraStruct R A] {a : A} (ρ : Coalgebra.Repr R a ι) :
    Nonempty (SumRepr R (CoalgebraStruct.comul a) ι) :=
  ⟨⟨ρ.index, ρ.left, ρ.right, ρ.eq⟩⟩

/-- The generator `g` of the group algebra `ℚ[ℤ/2]`. -/
noncomputable abbrev zmodTwoGen : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)

/-- The standard non-trivial R-matrix of `ℚ[ℤ/2]`: `R = ½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`. -/
noncomputable def zmodTwoRMatrix :
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ⊗[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  (1 / 2 : ℚ) • (1 ⊗ₜ 1 + 1 ⊗ₜ zmodTwoGen + zmodTwoGen ⊗ₜ 1 - zmodTwoGen ⊗ₜ zmodTwoGen)

/-- Lyubashenko's notation `R = ∑ R'ᵢ ⊗ R''ᵢ` for the R-matrix of `ℚ[ℤ/2]`, with four terms
`R' = (½, ½, ½ g, -½ g)` and `R'' = (1, g, 1, g)`. -/
noncomputable def zmodTwoRMatrixRepr : SumRepr ℚ zmodTwoRMatrix (Fin 4) where
  index := Finset.univ
  left := ![(1 / 2 : ℚ) • 1, (1 / 2 : ℚ) • 1, (1 / 2 : ℚ) • zmodTwoGen, -((1 / 2 : ℚ) • zmodTwoGen)]
  right := ![1, zmodTwoGen, 1, zmodTwoGen]
  eq := by
    simp [Fin.sum_univ_four, zmodTwoRMatrix, smul_add, TensorProduct.smul_tmul', sub_eq_add_neg,
      TensorProduct.neg_tmul]

end TensorProduct.SumRepr

namespace DiscConfiguration

open scoped ComplexConjugate Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] {n : ℕ}

/-- `z ↦ z̄` on the closed unit disc when `b`, the identity otherwise (the reparametrisation that
`homeoSubgroup` allows on each disc). -/
def conjIf (b : Bool) (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  if b then ⟨conj (z : ℂ), mem_closedBall_zero_iff.2 <|
    (Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 z.2)⟩ else z

theorem conjIf_conjIf (b b' : Bool) (z : Metric.closedBall (0 : ℂ) 1) :
    conjIf b (conjIf b' z) = conjIf (xor b b') z := by
  cases b <;> cases b' <;> exact Subtype.ext (by
    simp only [conjIf, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false, Bool.bne_true,
      Bool.bne_false, Bool.not_false, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Subtype.coe_eta])

theorem continuous_conjIf (b : Bool) : Continuous (conjIf b) := by
  cases b
  · exact continuous_id
  · exact (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

theorem isEmbedding_conjIf (b : Bool) : Topology.IsEmbedding (conjIf b) :=
  Function.LeftInverse.isEmbedding (f := conjIf b)
    (fun z => by rw [conjIf_conjIf, Bool.xor_self]; rfl) (continuous_conjIf b) (continuous_conjIf b)

theorem range_comp_conjIf {α : Type*} (g : Metric.closedBall (0 : ℂ) 1 → α) (b : Bool) :
    Set.range (g ∘ conjIf b) = Set.range g :=
  Function.Surjective.range_comp
    (fun z => ⟨conjIf b z, by rw [conjIf_conjIf, Bool.xor_self]; rfl⟩) g

/-- `D` with the parametrisation of the `i`-th disc reflected, `z ↦ D.disc i z̄`: the same discs,
one of them facing the other way. -/
def reflect (D : DiscConfiguration Y n) (i : Fin n) : DiscConfiguration Y n where
  disc j := D.disc j ∘ conjIf (decide (j = i))
  isEmbedding j := (D.isEmbedding j).comp (isEmbedding_conjIf _)
  disjoint j j' h := by simpa only [range_comp_conjIf] using D.disjoint h
  disjoint_boundary j := by simpa only [range_comp_conjIf] using D.disjoint_boundary j

theorem reflect_reflect (D : DiscConfiguration Y n) (i : Fin n) :
    (D.reflect i).reflect i = D := by
  obtain ⟨d, _, _, _⟩ := D
  simp only [reflect, mk.injEq]
  funext j z
  simp only [Function.comp_apply, conjIf_conjIf, Bool.xor_self]
  rfl

/-- The mapping class of `Y` with the discs of `D` at the end of a framed braid. -/
def toMappingClass (D : DiscConfiguration Y n) :
    D.framedBraidGroup →* Homeomorph.SubgroupMappingClassGroup D.homeoSubgroup :=
  QuotientGroup.lift _
    { toFun := fun F : D.motionSubgroup => (⟨F.1 1, F.2.2.2.2.2⟩ : D.homeoSubgroup)
      map_one' := rfl
      map_mul' := fun _ _ => rfl } fun F ⟨H, h, _, h0, h1⟩ => by
    refine (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨fun s => (H s).1 1,
      h.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)), ?_, ?_,
      fun s => (H s).2.2.2.2.2⟩)
    · simp only [h0]; rfl
    · simp only [h1]

theorem toMappingClass_mk (D : DiscConfiguration Y n) (F : D.motionSubgroup) :
    D.toMappingClass (QuotientGroup.mk F) = QuotientGroup.mk ⟨F.1 1, F.2.2.2.2.2⟩ := rfl

/-- A homeomorphism whose mapping class is trivial is isotopic to the identity. -/
theorem exists_isotopy_of_mem_normalClosure [T2Space Y] (S : Subgroup (Y ≃ₜ Y)) {f : S}
    (hf : f ∈ Subgroup.normalClosure {f | Homeomorph.IsIsotopicToOne S f}) :
    ∃ F : unitInterval → S, Continuous (fun p : unitInterval × Y => (F p.1).1 p.2) ∧
      Continuous (fun p : unitInterval × Y => (F p.1).1.symm p.2) ∧ F 0 = 1 ∧ F 1 = f := by
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
  have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  let N : Subgroup S :=
    { carrier := {f | ∃ F : unitInterval → S,
        Continuous (fun p : unitInterval × Y => (F p.1).1 p.2) ∧
        Continuous (fun p : unitInterval × Y => (F p.1).1.symm p.2) ∧ F 0 = 1 ∧ F 1 = f}
      one_mem' := ⟨1, continuous_snd, continuous_snd, rfl, rfl⟩
      mul_mem' := fun ⟨F, h, h', h0, h1⟩ ⟨K, k, k', k0, k1⟩ =>
        ⟨F * K, h.comp (continuous_fst.prodMk k), k'.comp (continuous_fst.prodMk h'),
          (congrArg₂ (· * ·) h0 k0).trans (one_mul 1), congrArg₂ (· * ·) h1 k1⟩
      inv_mem' := fun ⟨F, h, h', h0, h1⟩ =>
        ⟨F⁻¹, h', h, (congrArg (·⁻¹) h0).trans inv_one, congrArg (·⁻¹) h1⟩ }
  have hN : N.Normal := ⟨fun f ⟨F, h, h', h0, h1⟩ g =>
    ⟨fun t => g * F t * g⁻¹,
      g.1.continuous.comp (h.comp (continuous_fst.prodMk (g.1.symm.continuous.comp continuous_snd))),
      g.1.continuous.comp (h'.comp (continuous_fst.prodMk (g.1.symm.continuous.comp continuous_snd))),
      by simp only [h0, mul_one, mul_inv_cancel], by simp only [h1]⟩⟩
  refine Subgroup.normalClosure_le_normal (N := N) ?_ hf
  rintro f ⟨F, h, h0, h1, hS⟩
  exact ⟨fun t => ⟨F t, hS t⟩, h, FurtherNotions.OpenSurface.continuous_symm_apply F h, Subtype.ext h0,
    Subtype.ext h1⟩

/-- The source's description: the ends of the framed braids form the kernel `G` of
`M(Y') → M(Y)`. -/
theorem range_toMappingClass [T2Space Y] (D : DiscConfiguration Y n) :
    D.toMappingClass.range = D.forgetKernel := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨F, rfl⟩
    obtain ⟨⟨F, h, h', hb, h0, h1⟩, rfl⟩ := QuotientGroup.mk_surjective F
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure
      ⟨F, h, h0, rfl, fun t => ⟨hb t, 1, fun _ => false, fun i => i.elim0⟩⟩)
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    rw [forgetKernel, MonoidHom.mem_ker, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hx
    obtain ⟨F, h, h', h0, h1⟩ := exists_isotopy_of_mem_normalClosure _ hx
    have h1' : (F 1).1 = f.1 := congrArg Subtype.val h1
    exact ⟨QuotientGroup.mk ⟨fun t => (F t).1, h, h', fun t => (F t).2.1, congrArg Subtype.val h0,
      (congrArg (· ∈ D.homeoSubgroup) h1').mpr f.2⟩, congrArg QuotientGroup.mk (Subtype.ext h1')⟩

/-- Two framed braids with the same end differ by a loop of homeomorphisms of `Y`. -/
theorem exists_loop_of_toMappingClass_eq_one [T2Space Y] (D : DiscConfiguration Y n)
    {b : D.framedBraidGroup} (hb : D.toMappingClass b = 1) :
    ∃ F : D.motionSubgroup, F.1 1 = 1 ∧ QuotientGroup.mk F = b := by
  obtain ⟨F, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨K, k, k', k0, k1⟩ := exists_isotopy_of_mem_normalClosure _ ((QuotientGroup.eq_one_iff _).1 hb)
  have h1 : (K 1).1 = F.1 1 := congrArg Subtype.val k1
  have h0 : (K 0).1 = 1 := congrArg Subtype.val k0
  have hK : ∀ r : unitInterval → unitInterval, Continuous r → r 0 = 0 →
      (fun t => (K (r t)).1) ∈ D.motionSubgroup := fun r hr hr0 =>
    ⟨k.comp ((hr.comp continuous_fst).prodMk continuous_snd),
      k'.comp ((hr.comp continuous_fst).prodMk continuous_snd), fun t => (K (r t)).2.1,
      by simp only [hr0, h0], (K (r 1)).2⟩
  refine ⟨F * ⟨_, hK id continuous_id rfl⟩⁻¹, ?_, ?_⟩
  · change F.1 1 * (K 1).1⁻¹ = 1
    rw [h1, mul_inv_cancel]
  · rw [QuotientGroup.mk_mul, mul_eq_left, QuotientGroup.eq_one_iff, inv_mem_iff]
    refine ⟨fun s => ⟨fun t => (K (s * t)).1, hK _ (continuous_const.mul continuous_id) (mul_zero s)⟩,
      k.comp ((continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd),
      k'.comp ((continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd), ?_, ?_⟩
    · exact Subtype.ext (funext fun t => by simp only [zero_mul, h0]; rfl)
    · exact Subtype.ext (funext fun t => by simp only [one_mul, id])

/-- If the loops of homeomorphisms of `Y` fixed on the boundary contract, the framed braid group is
the kernel `G` of `M(Y') → M(Y)`, as in the source. -/
theorem nonempty_mulEquiv_forgetKernel [T2Space Y] (D : DiscConfiguration Y n)
    (h : ∀ F : D.motionSubgroup, F.1 1 = 1 → F ∈ D.nullMotionSubgroup) :
    Nonempty (D.framedBraidGroup ≃* D.forgetKernel) := by
  have hi : Function.Injective D.toMappingClass := (injective_iff_map_eq_one _).2 fun b hb => by
    obtain ⟨F, hF, rfl⟩ := D.exists_loop_of_toMappingClass_eq_one hb
    exact (QuotientGroup.eq_one_iff F).2 (h F hF)
  exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr D.range_toMappingClass)⟩

/-- With no discs there is only the trivial framed braid. -/
theorem subsingleton_framedBraidGroup (D : DiscConfiguration Y 0) : Subsingleton D.framedBraidGroup := by
  refine QuotientGroup.subsingleton_iff.2 (eq_top_iff.2 fun F _ => ?_)
  obtain ⟨h, h', hb, h0, h1⟩ := F.2
  refine ⟨fun s => ⟨fun t => F.1 (s * t), ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨h.comp (((continuous_const.mul continuous_fst)).prodMk continuous_snd),
      h'.comp (((continuous_const.mul continuous_fst)).prodMk continuous_snd), fun t => hb _,
      by simp only [mul_zero, h0], hb _, 1, fun _ => false, fun i => i.elim0⟩
  · exact h.comp ((continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd)
  · exact h'.comp ((continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd)
  · exact Subtype.ext (funext fun t => by simp only [zero_mul, h0]; rfl)
  · exact Subtype.ext (funext fun t => by simp only [one_mul])

/-- Two distinct discs of a configuration are different maps (the discs are disjoint). -/
theorem disc_zero_ne_disc_one (D : DiscConfiguration Y 2) : D.disc 0 ≠ D.disc 1 := by
  intro h
  have hd : Disjoint (Set.range (D.disc 0)) (Set.range (D.disc 1)) :=
    D.disjoint (show (0 : Fin 2) ≠ 1 by decide)
  rw [← h, disjoint_self, Set.bot_eq_empty, Set.range_eq_empty_iff] at hd
  exact hd.false ⟨0, by simp⟩

/-- A disc is embedded: its centre and the boundary point `1` have different images. -/
theorem disc_center_ne (D : DiscConfiguration Y n) (i : Fin n) :
    D.disc i ⟨0, by simp⟩ ≠ D.disc i ⟨1, by simp⟩ := fun h => by
  simpa using congrArg Subtype.val ((D.isEmbedding i).injective h)

/-- The disc permutation of an element of `homeoSubgroup` is unique (the discs are disjoint and
nonempty). -/
theorem perm_unique (D : DiscConfiguration Y n) (f : Y ≃ₜ Y) {p p' : Equiv.Perm (Fin n)}
    (hp : ∀ i z, f (D.disc i z) = D.disc (p i) z)
    (hp' : ∀ i z, f (D.disc i z) = D.disc (p' i) z) : p = p' := by
  refine Equiv.ext fun i => ?_
  by_contra hne
  have z : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  exact Set.disjoint_left.1 (D.disjoint hne) ⟨z, rfl⟩ ⟨z, (hp' i z).symm.trans (hp i z)⟩

/-- An isotopy to `1` inside `homeoSubgroup` fixes every disc pointwise (`Y` Hausdorff): along the
isotopy the image of `D.disc j z` stays in the finite, hence discrete, set `{D.disc m z}`. -/
theorem apply_disc_eq_of_isIsotopicToOne [T2Space Y] (D : DiscConfiguration Y n)
    {f : D.homeoSubgroup} (hf : Homeomorph.IsIsotopicToOne D.homeoSubgroup f) (j : Fin n)
    (z : Metric.closedBall (0 : ℂ) 1) : (f : Y ≃ₜ Y) (D.disc j z) = D.disc j z := by
  obtain ⟨F, hF, h0, h1, hS⟩ := hf
  have hc : Continuous fun t : unitInterval => F t (D.disc j z) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hmem : ∀ t : unitInterval,
      F t (D.disc j z) ∈ Set.range fun m : Fin n × Bool => D.disc m.1 (conjIf m.2 z) := fun t => by
    obtain ⟨p, δ, hp⟩ := (hS t).2
    exact ⟨(p j, δ j), (hp j z).symm⟩
  have h := congrArg Subtype.val
    (PreconnectedSpace.constant inferInstance (hc.codRestrict hmem) (x := 1) (y := 0))
  change F 1 (D.disc j z) = F 0 (D.disc j z) at h
  rw [h1, h0] at h
  exact h

/-- A homeomorphism in `homeoSubgroup` that moves a disc is not isotopic to `1` in
`homeoSubgroup`, even up to products of conjugates: its mapping class is non-trivial. -/
theorem mk_ne_one_of_perm_ne [T2Space Y] (D : DiscConfiguration Y n) (f : D.homeoSubgroup)
    (i : Fin n) (p : Equiv.Perm (Fin n)) (hp : p i ≠ i)
    (hf : ∀ j z, (f : Y ≃ₜ Y) (D.disc j z) = D.disc (p j) z) :
    (QuotientGroup.mk f : Homeomorph.SubgroupMappingClassGroup D.homeoSubgroup) ≠ 1 := by
  let P : Subgroup D.homeoSubgroup :=
    { carrier := {g | ∀ j z, (g : Y ≃ₜ Y) (D.disc j z) = D.disc j z}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {a b} ha hb j z => by
        rw [Subgroup.coe_mul, Homeomorph.mul_apply, hb j z, ha j z]
      inv_mem' := fun {a} ha j z => by
        rw [Subgroup.coe_inv, Homeomorph.inv_apply, Homeomorph.symm_apply_eq, ha j z] }
  have hP : P.Normal := ⟨fun a ha g j z => by
    obtain ⟨-, q, δ, hq⟩ := (g⁻¹).2
    change (g * a * g⁻¹ : D.homeoSubgroup).1 (D.disc j z) = D.disc j z
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Homeomorph.mul_apply, Homeomorph.mul_apply, hq, ha,
      ← hq, Subgroup.coe_inv, Homeomorph.inv_apply, Homeomorph.apply_symm_apply]⟩
  intro h
  rw [QuotientGroup.eq_one_iff] at h
  have hfP : f ∈ P :=
    Subgroup.normalClosure_le_normal (N := P) (fun g hg => apply_disc_eq_of_isIsotopicToOne D hg) h
  exact hp (congrArg (· i) (perm_unique D f (p' := 1) hf fun j z => hfP j z))

/-- Reflecting one disc's parametrisation does not change the homeomorphisms of `Y'` respecting
the parametrised boundary. -/
theorem homeoSubgroup_le_reflect (D : DiscConfiguration Y n) (i : Fin n) :
    D.homeoSubgroup ≤ (D.reflect i).homeoSubgroup := by
  rintro f ⟨hf, p, δ, hp⟩
  refine ⟨hf, p, fun j => xor (decide (p j = i)) (xor (δ j) (decide (j = i))), fun j z => ?_⟩
  change f (D.disc j (conjIf _ z)) = D.disc (p j) (conjIf _ (conjIf _ z))
  rw [show f (D.disc j (conjIf _ z)) = D.disc (p j) (conjIf (δ j) (conjIf _ z)) from hp j _,
    conjIf_conjIf, conjIf_conjIf]
  dsimp only
  cases δ j <;> cases decide (j = i) <;> cases decide (p j = i) <;> rfl

/-- Reflecting one disc's parametrisation leaves `homeoSubgroup` unchanged: the group does not
depend on which way the parametrisations face (the source's all face the same way). -/
theorem homeoSubgroup_reflect (D : DiscConfiguration Y n) (i : Fin n) :
    (D.reflect i).homeoSubgroup = D.homeoSubgroup :=
  le_antisymm (by simpa only [reflect_reflect] using homeoSubgroup_le_reflect (D.reflect i) i)
    (homeoSubgroup_le_reflect D i)

/-- The framed braid group depends on a configuration only through `homeoSubgroup`. -/
theorem nonempty_mulEquiv_of_homeoSubgroup_eq {m : ℕ} (D : DiscConfiguration Y n)
    (D' : DiscConfiguration Y m) (h : D.homeoSubgroup = D'.homeoSubgroup) :
    Nonempty (D.framedBraidGroup ≃* D'.framedBraidGroup) := by
  have e (F : unitInterval → (Y ≃ₜ Y)) : F ∈ D.motionSubgroup ↔ F ∈ D'.motionSubgroup := by
    change _ ∧ _ ↔ _ ∧ _
    rw [h]
  refine ⟨QuotientGroup.congr _ _ (MulEquiv.subgroupCongr (Subgroup.ext e)) (Subgroup.ext fun F => ?_)⟩
  constructor
  · rintro ⟨_, ⟨H, a, b, c, rfl⟩, rfl⟩
    exact ⟨fun s => ⟨(H s).1, (e _).1 (H s).2⟩, a, b, Subtype.ext (congrArg Subtype.val c :), rfl⟩
  · rintro ⟨H, a, b, c, rfl⟩
    exact ⟨⟨(H 1).1, (e _).2 (H 1).2⟩, ⟨fun s => ⟨(H s).1, (e _).2 (H s).2⟩, a, b,
      Subtype.ext (congrArg Subtype.val c :), rfl⟩, rfl⟩

/-- Reflecting one disc's parametrisation leaves the framed braid group unchanged up to
isomorphism: it does not depend on which way the discs face. -/
theorem nonempty_framedBraidGroup_reflect (D : DiscConfiguration Y n) (i : Fin n) :
    Nonempty ((D.reflect i).framedBraidGroup ≃* D.framedBraidGroup) :=
  nonempty_mulEquiv_of_homeoSubgroup_eq _ _ (homeoSubgroup_reflect D i)

end DiscConfiguration

/-! ### The plane with one disc -/

namespace FramedBraidPlane

open DiscConfiguration Complex Topology
open scoped Manifold ComplexConjugate

noncomputable section

/-- The plane as an open subset of the half plane: `z ↦ (exp (re z), im z)`. -/
def chart : OpenPartialHomeomorph ℂ (EuclideanHalfSpace 2) where
  toFun z := ⟨!₂[Real.exp z.re, z.im], by simpa using (Real.exp_pos _).le⟩
  invFun p := ⟨Real.log (p.1 0), p.1 1⟩
  source := Set.univ
  target := {p | 0 < p.1 0}
  map_source' z _ := by simpa using Real.exp_pos _
  map_target' _ _ := trivial
  left_inv' z _ := by simp
  right_inv' p hp := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa using Real.exp_log hp
    · simp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_exp.comp Complex.continuous_re
    · exact Complex.continuous_im
  continuousOn_invFun := by
    have h0 : ContinuousOn (fun p : EuclideanHalfSpace 2 => Real.log (p.1 0)) {p | 0 < p.1 0} :=
      ContinuousOn.log (by fun_prop) fun p hp => ne_of_gt hp
    have h1 : ContinuousOn (fun p : EuclideanHalfSpace 2 => p.1 1) {p | 0 < p.1 0} := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h0.prodMk h1)

/-- The plane, charted on the half plane. -/
local instance : ChartedSpace (EuclideanHalfSpace 2) ℂ := chart.singletonChartedSpace rfl

theorem boundary_empty : (𝓡∂ 2).boundary ℂ = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [← ModelWithCorners.compl_interior, Set.notMem_compl_iff]
  change extChartAt (𝓡∂ 2) z z ∈ interior (Set.range (𝓡∂ 2))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact Real.exp_pos z.re

/-- The unit disc of the plane. -/
def unitDisc : DiscConfiguration ℂ 1 where
  disc _ z := z
  isEmbedding _ := IsEmbedding.subtypeVal
  disjoint i j h := (h (Subsingleton.elim i j)).elim
  disjoint_boundary _ := by rw [boundary_empty]; exact Set.disjoint_empty _

/-- Two discs of the plane that face opposite ways: `z + 2` and its mirror image `-z̄ - 2`. -/
def oppositeDiscs : DiscConfiguration ℂ 2 where
  disc := ![fun z => z + 2, fun z => -conj (z : ℂ) - 2]
  isEmbedding i := by
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
    fin_cases i
    · exact (Continuous.isClosedEmbedding (by dsimp; fun_prop) fun z w h => Subtype.ext (by
        simpa using h)).isEmbedding
    · exact (Continuous.isClosedEmbedding
        (((Complex.continuous_conj.comp continuous_subtype_val).neg).sub continuous_const)
        fun z w h => Subtype.ext ((starRingEnd ℂ).injective (by simpa using h))).isEmbedding
  disjoint := by
    have key (z w : Metric.closedBall (0 : ℂ) 1) : (z : ℂ) + 2 ≠ -conj (w : ℂ) - 2 := fun h => by
      have hz := (abs_le.1 ((abs_re_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.1 z.2))).1
      have hw := (abs_le.1 ((abs_re_le_norm (w : ℂ)).trans (mem_closedBall_zero_iff.1 w.2))).1
      have := congrArg re h
      simp at this
      linarith
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, h⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact key z w h.symm
    · exact key w z h
    · exact hij rfl
  disjoint_boundary _ := by rw [boundary_empty]; exact Set.disjoint_empty _

/-- The half turn of the plane exchanges the two discs, each of them mirrored. -/
theorem neg_mem_homeoSubgroup : Homeomorph.neg ℂ ∈ oppositeDiscs.homeoSubgroup := by
  refine ⟨fun y hy => by rw [boundary_empty] at hy; exact hy.elim, Equiv.swap 0 1, fun _ => true,
    fun i z => ?_⟩
  fin_cases i
  · change -((z : ℂ) + 2) = -conj (conj (z : ℂ)) - 2
    rw [conj_conj]
    ring
  · change -(-conj (z : ℂ) - 2) = conj (z : ℂ) + 2
    ring

/-- Alexander's trick at infinity: a homeomorphism of the plane that fixes the unit disc is isotopic to
the identity through such homeomorphisms. -/
theorem isotopic {f : ℂ ≃ₜ ℂ} (h : ∀ z, ‖z‖ ≤ 1 → f z = z) (hf : f ∈ unitDisc.homeoSubgroup) :
    Homeomorph.IsIsotopicToOne unitDisc.homeoSubgroup ⟨f, hf⟩ := by
  classical
  have mem {f : ℂ ≃ₜ ℂ} (h : ∀ z, ‖z‖ ≤ 1 → f z = z) : f ∈ unitDisc.homeoSubgroup :=
    ⟨fun y hy => by rw [boundary_empty] at hy; exact hy.elim, 1, fun _ => false, fun _ z =>
      h z (mem_closedBall_zero_iff.1 z.2)⟩
  let F : unitInterval → (ℂ ≃ₜ ℂ) := fun t =>
    if ht : (t : ℂ) = 0 then 1 else
      ((Homeomorph.mulLeft₀ (t : ℂ) ht).trans f).trans (Homeomorph.mulLeft₀ (t : ℂ) ht).symm
  have hF0 (t : unitInterval) (ht : (t : ℂ) ≠ 0) (z : ℂ) : F t z = (t : ℂ)⁻¹ * f (t * z) := by
    simp only [F, dif_neg ht]; rfl
  have hF1 (t : unitInterval) (z : ℂ) (hz : ‖(t : ℂ) * z‖ ≤ 1) : F t z = z := by
    by_cases ht : (t : ℂ) = 0
    · simp only [F, dif_pos ht]; rfl
    · rw [hF0 t ht, h _ hz, inv_mul_cancel_left₀ ht]
  refine ⟨F, ?_, ?_, ?_, fun t => mem fun z hz => hF1 t z ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, z⟩
    have hc : Continuous fun p : unitInterval × ℂ => ((p.1 : ℝ) : ℂ) := by fun_prop
    by_cases ht : (t : ℂ) = 0
    · have hU : {p : unitInterval × ℂ | ‖((p.1 : ℝ) : ℂ) * p.2‖ < 1} ∈ 𝓝 (t, z) :=
        (isOpen_lt (hc.mul continuous_snd).norm continuous_const).mem_nhds (by
            change ‖((t : ℝ) : ℂ) * z‖ < 1
            rw [ht, zero_mul, norm_zero]; exact one_pos)
      exact continuousAt_snd.congr
        (Filter.mem_of_superset hU fun p hp => (hF1 _ _ (le_of_lt hp)).symm)
    · have hU : {p : unitInterval × ℂ | ((p.1 : ℝ) : ℂ) ≠ 0} ∈ 𝓝 (t, z) :=
        (isOpen_ne_fun hc continuous_const).mem_nhds ht
      have : ContinuousAt (fun p : unitInterval × ℂ =>
          ((p.1 : ℝ) : ℂ)⁻¹ * f (((p.1 : ℝ) : ℂ) * p.2)) (t, z) :=
        (hc.continuousAt.inv₀ ht).mul (f.continuous.comp (hc.mul continuous_snd)).continuousAt
      exact this.congr (Filter.mem_of_superset hU fun p hp => (hF0 _ hp _).symm)
  · ext z; exact hF1 0 z (by simp)
  · ext z
    simpa using hF0 1 (by simp) z
  · rw [norm_mul, norm_real, Real.norm_of_nonneg t.2.1]
    exact mul_le_one₀ t.2.2 (norm_nonneg _) hz

/-- On the plane with one disc the square of each mapping class is trivial, in particular that of each
element of the kernel `G`. -/
theorem mul_self_eq_one (g : Homeomorph.SubgroupMappingClassGroup unitDisc.homeoSubgroup) :
    g * g = 1 := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  refine Subgroup.subset_normalClosure (isotopic (fun z hz => ?_) _)
  obtain ⟨_, p, δ, hp⟩ := hf
  have h2 := hp 0 ⟨z, mem_closedBall_zero_iff.2 hz⟩
  have h3 := hp 0 ⟨conj z, mem_closedBall_zero_iff.2 (by simpa using hz)⟩
  change f (f z) = z
  cases hd : δ 0
  · simp only [unitDisc, hd] at h2
    have h4 : f z = z := h2
    rw [h4, h4]
  · simp only [unitDisc, hd, if_true, conj_conj] at h2 h3
    rw [h2, h3]

/-- The full twist: the plane turns once about the centre of the disc. -/
def twist : unitDisc.motionSubgroup where
  val t := Homeomorph.mulLeft₀ (exp (2 * Real.pi * I * (t : ℝ))) (exp_ne_zero _)
  property := by
    refine ⟨?_, ?_, fun t y hy => ?_, ?_, ?_⟩
    · change Continuous fun p : unitInterval × ℂ => exp (2 * Real.pi * I * (p.1 : ℝ)) * p.2
      fun_prop
    · change Continuous fun p : unitInterval × ℂ => (exp (2 * Real.pi * I * (p.1 : ℝ)))⁻¹ * p.2
      exact ((by fun_prop : Continuous fun p : unitInterval × ℂ =>
        exp (2 * Real.pi * I * (p.1 : ℝ))).inv₀ fun _ => exp_ne_zero _).mul continuous_snd
    · rw [boundary_empty] at hy
      exact hy.elim
    · ext z
      simp
    · have h : (Homeomorph.mulLeft₀ (exp (2 * Real.pi * I * ((1 : unitInterval) : ℝ)))
          (exp_ne_zero _) : ℂ ≃ₜ ℂ) = 1 := by
        ext z
        simp
      exact (congrArg (· ∈ unitDisc.homeoSubgroup) h).mpr (one_mem _)

theorem twist_pow_apply (k : ℕ) (t : unitInterval) (z : ℂ) :
    (twist ^ k).1 t z = exp (k * (2 * Real.pi * I * (t : ℝ))) * z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change (twist ^ k).1 t (exp (2 * Real.pi * I * (t : ℝ)) * z) = _
    rw [ih, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring

theorem eq_of_exp_eq {u v : unitInterval → ℂ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ a, exp (u a) = exp (v a)) (h0 : u 0 = v 0) : u 1 = v 1 :=
  congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hu hv (funext fun a => Subtype.ext (h a)) 0 h0) 1

/-- The full twist has infinite order in the framed braid group of the plane. -/
theorem twist_pow_ne_one {k : ℕ} (hk : k ≠ 0) :
    (QuotientGroup.mk twist : unitDisc.framedBraidGroup) ^ k ≠ 1 := by
  intro h
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
  obtain ⟨H, hH, -, h0, h1⟩ := h
  have hval : ∀ s : unitInterval, (H s).1 1 1 - (H s).1 1 0 = 1 := by
    intro s
    obtain ⟨-, p, δ, hp⟩ := (H s).2.2.2.2.2
    have e1 := hp 0 ⟨1, by simp⟩
    have e0 := hp 0 ⟨0, by simp⟩
    simp only [unitDisc, map_one, map_zero, ite_self] at e1 e0
    rw [e1, e0, sub_zero]
  let P : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  obtain ⟨L, hL, hexp⟩ := CircleLog.exists_continuous_log
    (fun q : ℝ × ℝ => (H (P q.1)).1 (P q.2) 1 - (H (P q.1)).1 (P q.2) 0)
    (by
      have hP : Continuous P := continuous_projIcc
      exact (hH.comp ((hP.comp continuous_fst).prodMk ((hP.comp continuous_snd).prodMk
        continuous_const))).sub (hH.comp ((hP.comp continuous_fst).prodMk
          ((hP.comp continuous_snd).prodMk continuous_const))))
    fun q => sub_ne_zero.2 fun e => one_ne_zero (((H (P q.1)).1 (P q.2)).injective e)
  have hP : ∀ a : unitInterval, P a = a := Set.projIcc_val zero_le_one
  have hP0 : P 0 = 0 := hP 0
  have hP1 : P 1 = 1 := hP 1
  have bot : ∀ s : ℝ, exp (L (s, 0)) = 1 := fun s => by
    rw [hexp, hP0, (H (P s)).2.2.2.2.1]
    simp
  have top : ∀ s : ℝ, exp (L (s, 1)) = 1 := fun s => by rw [hexp, hP1, hval]
  have left : ∀ t : ℝ, exp (L (0, t)) = 1 := fun t => by
    rw [hexp, hP0, h0]
    simp
  have e1 : L (1, 0) = L (0, 0) := eq_of_exp_eq (u := fun a => L (a, 0)) (v := fun _ => L (0, 0))
    (by fun_prop) continuous_const (fun a => by rw [bot, bot]) rfl
  have e2 : L (0, 1) = L (0, 0) := eq_of_exp_eq (u := fun a => L (0, a)) (v := fun _ => L (0, 0))
    (by fun_prop) continuous_const (fun a => by rw [left, left]) rfl
  have e3 : L (1, 1) = L (0, 1) := eq_of_exp_eq (u := fun a => L (a, 1)) (v := fun _ => L (0, 1))
    (by fun_prop) continuous_const (fun a => by rw [top, top]) rfl
  have e4 : L (1, 1) = L (1, 0) + k * (2 * Real.pi * I * ((1 : unitInterval) : ℝ)) :=
    eq_of_exp_eq (u := fun a => L (1, a))
      (v := fun a => L (1, 0) + k * (2 * Real.pi * I * (a : ℝ))) (by fun_prop) (by fun_prop)
      (fun a => by
        rw [exp_add, bot, one_mul, hexp, hP1, hP, h1, twist_pow_apply, twist_pow_apply]
        simp) (by simp)
  rw [e3, e2, e1] at e4
  simp [hk, Real.pi_ne_zero] at e4

/-- The framed braid group of the plane on one disc has an element of infinite order. -/
theorem exists_forall_pow_ne_one :
    ∃ b : unitDisc.framedBraidGroup, ∀ k : ℕ, k ≠ 0 → b ^ k ≠ 1 :=
  ⟨_, fun _ => twist_pow_ne_one⟩

end

end FramedBraidPlane

namespace CategoryTheory.MonoidalCategory

variable (k : Type*) {C : Type*} [Semiring k] [Category C] [MonoidalCategory C] [Preadditive C]
  [Linear k C]

/-- Braiding `E^r_{ijm} → E^r_{jim} → E^r_{ijm}` is the double braiding `c_{j,i} c_{i,j} ⊗ id`. -/
theorem tripleFusionBraid_tripleFusionBraid [BraidedCategory C] (r i j m : C)
    (f : TripleFusionSpace r i j m) :
    tripleFusionBraid k r j i m (tripleFusionBraid k r i j m f) =
      f ≫ (α_ i j m).inv ≫ ((β_ i j).hom ≫ (β_ j i).hom) ▷ m ≫ (α_ i j m).hom := by
  simp [tripleFusionBraid, Linear.homCongr_apply]

/-- In a symmetric category the identification `E^r_{ijm} ≅ E^r_{jim}` is an involution. -/
theorem tripleFusionBraid_involutive [SymmetricCategory C] (r i j m : C)
    (f : TripleFusionSpace r i j m) :
    tripleFusionBraid k r j i m (tripleFusionBraid k r i j m f) = f := by
  rw [tripleFusionBraid_tripleFusionBraid, SymmetricCategory.symmetry]
  simp

end CategoryTheory.MonoidalCategory

namespace FusionCategoryPrep

open Limits

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The unit disc `z ↦ (re z + 2, im z + c)` in the half-plane, away from the boundary
`x₀ = 0`. -/
noncomputable def discMap (c : ℝ) (z : Metric.closedBall (0 : ℂ) 1) : EuclideanHalfSpace 2 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(z : ℂ).re + 2, (z : ℂ).im + c], by
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    have h2 := Complex.abs_re_le_norm (z : ℂ)
    have h3 := neg_abs_le (z : ℂ).re
    simp
    linarith⟩

theorem discMap_zero (c : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    (discMap c z).1 0 = (z : ℂ).re + 2 := rfl

theorem discMap_one (c : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    (discMap c z).1 1 = (z : ℂ).im + c := rfl

theorem abs_im_le (z : Metric.closedBall (0 : ℂ) 1) : |(z : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp z.2)

theorem continuous_discMap (c : ℝ) : Continuous (discMap c) := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (Complex.continuous_re.comp continuous_subtype_val).add continuous_const
  · exact (Complex.continuous_im.comp continuous_subtype_val).add continuous_const

theorem injective_discMap (c : ℝ) : Function.Injective (discMap c) := by
  intro z w h
  have h0 := congrArg (fun p : EuclideanHalfSpace 2 => p.1 0) h
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) h
  simp only [discMap_zero, discMap_one, add_left_inj] at h0 h1
  exact Subtype.ext (Complex.ext h0 h1)

instance compactSpace_closedBall : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)

instance t2Space_euclideanHalfSpace : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

theorem isEmbedding_discMap (c : ℝ) : Topology.IsEmbedding (discMap c) :=
  ((continuous_discMap c).isClosedEmbedding (injective_discMap c)).isEmbedding

open scoped Manifold in
/-- A point of `EuclideanHalfSpace 2` (charted on itself) is a boundary point iff `x₀ = 0`. -/
theorem mem_boundary_iff (p : EuclideanHalfSpace 2) :
    p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ p.1 0 = 0 := by
  change extChartAt (𝓡∂ 2) p p ∈ frontier (Set.range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm, chartAt_self_eq]

/-- `Hom(𝟙, W) ≃ W` in `Vec_ℂ`, `f ↦ f 1`. -/
def homUnitEquiv (W : FGModuleCat.{0} ℂ) : (𝟙_ (FGModuleCat.{0} ℂ) ⟶ W) ≃ₗ[ℂ] W where
  toFun f := f.hom.hom (1 : ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℂ _))
  right_inv w := one_smul ℂ w

/-- A monomorphism of `Vec_ℂ` is injective. -/
theorem injective_of_mono {X Y : FGModuleCat.{0} ℂ} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of ℂ (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

section GradedVec

open GradedObject.Monoidal

variable (G : Type) [CommGroup G] [Finite G]

/-- The symmetric braiding `x ⊗ y ↦ y ⊗ x` of `Vec_G`: `C_β` for the bicharacter `β = 1`. -/
noncomputable instance gradedSymmetric : SymmetricCategory (GrFGModuleCat ℂ G) := by
  classical exact GradedObject.symmetricCategory

variable {G}

open Classical in
/-- The line `ℂ` in degree `a`: the simple object `V_a` of `Vec_G`. -/
noncomputable def sing (a : Additive G) : GrFGModuleCat ℂ G :=
  (GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} ℂ))

theorem finrank_eq_zero_of_isZero {V : FGModuleCat.{0} ℂ} (h : IsZero V) :
    Module.finrank ℂ V = 0 := by
  have hV (x : V) : x = 0 := by
    simpa using congrArg (fun f : V ⟶ V => f.hom.hom x) (h.eq_of_src (𝟙 V) 0)
  haveI : Subsingleton V := ⟨fun x y => (hV x).trans (hV y).symm⟩
  exact Module.finrank_zero_of_subsingleton

theorem finrank_unit : Module.finrank ℂ (𝟙_ (FGModuleCat.{0} ℂ)) = 1 :=
  Module.finrank_self ℂ

theorem finrank_tensor (V W : FGModuleCat.{0} ℂ) :
    Module.finrank ℂ (V ⊗ W : FGModuleCat.{0} ℂ) = Module.finrank ℂ V * Module.finrank ℂ W :=
  Module.finrank_tensorProduct

open Classical in
theorem finrank_sing (a i : Additive G) :
    Module.finrank ℂ (sing a i) = if i = a then 1 else 0 := by
  unfold sing
  split_ifs with h
  · subst h
    rw [(FGModuleCat.isoToLinearEquiv (GradedObject.singleObjApplyIso i _)).finrank_eq]
    exact finrank_unit
  · exact finrank_eq_zero_of_isZero (GradedObject.isInitialSingleObjApply _ _ _ h).isZero

/-- Graded spaces with the same dimension in every degree are isomorphic. -/
theorem nonempty_iso_of_finrank {X Y : GrFGModuleCat ℂ G}
    (h : ∀ i, Module.finrank ℂ (X i) = Module.finrank ℂ (Y i)) : Nonempty (X ≅ Y) :=
  ⟨GradedObject.isoMk _ _ fun i => (LinearEquiv.ofFinrankEq _ _ (h i)).toFGModuleCatIso⟩

instance additive_eval (i : Additive G) :
    (GradedObject.eval i : GrFGModuleCat ℂ G ⥤ FGModuleCat.{0} ℂ).Additive where
  map_add := rfl

/-- `Hom(X, ⨁ S) ≃ Π j, Hom(X, S j)` over a finite index type. -/
noncomputable def homBiproductEquiv' {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [HasFiniteBiproducts C] {J : Type} [Fintype J] (X : C) (S : J → C) :
    (X ⟶ ⨁ S) ≃ₗ[ℂ] ((j : J) → (X ⟶ S j)) where
  toFun g j := g ≫ biproduct.π S j
  map_add' f g := by funext j; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext j; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun j => by simp only [biproduct.lift_π]
  right_inv h := by funext j; simp only [biproduct.lift_π]

theorem finrank_biproduct {J : Type} [Fintype J] (T : J → FGModuleCat.{0} ℂ) :
    Module.finrank ℂ (⨁ T : FGModuleCat.{0} ℂ) = ∑ j, Module.finrank ℂ (T j) := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv' _ _).finrank_eq,
    Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun j _ => (homUnitEquiv _).finrank_eq

theorem finrank_coproduct {J : Type} [Fintype J] (T : J → FGModuleCat.{0} ℂ) [HasCoproduct T] :
    Module.finrank ℂ (∐ T : FGModuleCat.{0} ℂ) = ∑ j, Module.finrank ℂ (T j) := by
  rw [← finrank_biproduct, (FGModuleCat.isoToLinearEquiv (biproduct.isoCoproduct T)).finrank_eq]

theorem finrank_biproduct_apply {J : Type} [Fintype J] (S : J → GrFGModuleCat ℂ G)
    (i : Additive G) : Module.finrank ℂ ((⨁ S) i) = ∑ j, Module.finrank ℂ (S j i) := by
  exact (FGModuleCat.isoToLinearEquiv ((GradedObject.eval i).mapBiproduct S)).finrank_eq.trans
    (finrank_biproduct _)

/-- `Vec_G` is semisimple: every object is a finite direct sum of lines `V_a`. -/
theorem exists_iso_biproduct_sing [Fintype G] (X : GrFGModuleCat ℂ G) :
    ∃ (n : ℕ) (g : Fin n → Additive G), Nonempty (X ≅ ⨁ fun j => sing (g j)) := by
  classical
  let eσ := Fintype.equivFin (Σ a : Additive G, Fin (Module.finrank ℂ (X a)))
  refine ⟨_, fun j => (eσ.symm j).1, nonempty_iso_of_finrank fun i => ?_⟩
  rw [finrank_biproduct_apply]
  refine Eq.trans ?_ (Equiv.sum_comp eσ.symm fun p => Module.finrank ℂ (sing p.1 i)).symm
  rw [Fintype.sum_sigma]
  simp [finrank_sing]

theorem mono_apply {X Y : GrFGModuleCat ℂ G} (f : X ⟶ Y) [Mono f] (i : Additive G) :
    Mono (f i) := by
  have : Mono ((piEquivalenceFunctorDiscrete (Additive G) (FGModuleCat.{0} ℂ)).functor.map f) :=
    inferInstance
  exact (NatTrans.mono_iff_mono_app _).1 this ⟨i⟩

theorem isZero_of_finrank {V : FGModuleCat.{0} ℂ} (h : Module.finrank ℂ V = 0) : IsZero V := by
  have := Module.finrank_zero_iff.mp h
  exact (IsZero.iff_id_eq_zero V).2 (by ext x; exact Subsingleton.elim _ _)

instance simple_sing (a : Additive G) : Simple (sing a) where
  mono_isIso_iff_nonzero {Y} f _ := by
    classical
    constructor
    · intro _ h0
      subst h0
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ sing a)
      rw [comp_zero] at h1
      replace h1 := h1.symm
      have h2 := finrank_eq_zero_of_isZero
        ((GradedObject.eval a).map_isZero ((IsZero.iff_id_eq_zero _).2 h1))
      change Module.finrank ℂ (sing a a) = 0 at h2
      rw [finrank_sing, if_pos rfl] at h2
      exact one_ne_zero h2
    · intro hf
      have hfa : f a ≠ 0 := by
        intro h
        refine hf (GradedObject.hom_ext _ _ fun i => ?_)
        by_cases hi : i = a
        · subst hi; exact h
        · exact (isZero_of_finrank (by rw [finrank_sing, if_neg hi])).eq_of_tgt _ _
      haveI (i : Additive G) : IsIso (f i) := by
        have hm := mono_apply f i
        by_cases hi : i = a
        · subst hi
          have hinj := injective_of_mono (f i)
          obtain ⟨y, hy⟩ : ∃ y, (f i).hom.hom y ≠ 0 := by
            by_contra! h
            exact hfa (by ext y; exact h y)
          have h1 : Module.finrank ℂ (sing i i) = 1 := by rw [finrank_sing, if_pos rfl]
          have hs : Function.Surjective (f i).hom.hom := fun w => by
            obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hy).1 h1 w
            exact ⟨c • y, by rw [map_smul, hc]⟩
          exact (LinearEquiv.ofBijective (f i).hom.hom ⟨hinj, hs⟩).toFGModuleCatIso.isIso_hom
        · have hz := isZero_of_finrank (V := sing a i) (by rw [finrank_sing, if_neg hi])
          have hY := IsZero.of_mono (f i) hz
          exact ⟨⟨0, hY.eq_of_src _ _, hz.eq_of_src _ _⟩⟩
      exact GradedObject.isIso_of_isIso_apply f

/-- Every simple object of `Vec_G` is a line `V_a`. -/
theorem exists_iso_sing_of_simple [Fintype G] (X : GrFGModuleCat ℂ G) [Simple X] :
    ∃ a, Nonempty (X ≅ sing a) := by
  obtain ⟨n, g, ⟨u⟩⟩ := exists_iso_biproduct_sing X
  cases n with
  | zero =>
    have h0 : u.inv = 0 := biproduct.hom_ext' _ _ fun j => j.elim0
    exact absurd (by rw [← u.hom_inv_id, h0, comp_zero]) (id_nonzero X)
  | succ n =>
    refine ⟨g 0, ⟨?_⟩⟩
    have hne : u.hom ≫ biproduct.π (fun j => sing (g j)) 0 ≠ 0 := by
      intro h
      have h1 : biproduct.ι (fun j => sing (g j)) 0 ≫ u.inv ≫ u.hom ≫
          biproduct.π (fun j => sing (g j)) 0 = 𝟙 _ := by simp
      rw [h, comp_zero, comp_zero] at h1
      exact id_nonzero _ h1.symm
    haveI := isIso_of_hom_simple hne
    exact asIso (u.hom ≫ biproduct.π (fun j => sing (g j)) 0)

theorem eq_of_iso_sing {a b : Additive G} (u : sing a ≅ sing b) : a = b := by
  classical
  have h := (FGModuleCat.isoToLinearEquiv ((GradedObject.eval a).mapIso u)).finrank_eq
  change Module.finrank ℂ (sing a a) = Module.finrank ℂ (sing b a) at h
  rw [finrank_sing, finrank_sing, if_pos rfl] at h
  by_contra hab
  rw [if_neg hab] at h
  exact one_ne_zero h

instance finite_hom (X Y : GrFGModuleCat ℂ G) : Module.Finite ℂ (X ⟶ Y) :=
  inferInstanceAs (Module.Finite ℂ (∀ i, X i ⟶ Y i))

theorem finrank_end_unit [Fintype G] :
    Module.finrank ℂ (𝟙_ (GrFGModuleCat ℂ G) ⟶ 𝟙_ (GrFGModuleCat ℂ G)) = 1 := by
  classical
  change Module.finrank ℂ (∀ i, (𝟙_ (GrFGModuleCat ℂ G) : GrFGModuleCat ℂ G) i ⟶
    (𝟙_ (GrFGModuleCat ℂ G) : GrFGModuleCat ℂ G) i) = 1
  rw [Module.finrank_pi_fintype, Finset.sum_eq_single (0 : Additive G)]
  · exact (Linear.homCongr ℂ (tensorUnit₀ (I := Additive G) (C := FGModuleCat.{0} ℂ))
      tensorUnit₀).finrank_eq.trans ((homUnitEquiv _).finrank_eq.trans finrank_unit)
  · intro i _ hi
    haveI : Subsingleton ((𝟙_ (GrFGModuleCat ℂ G) : GrFGModuleCat ℂ G) i ⟶
        (𝟙_ (GrFGModuleCat ℂ G) : GrFGModuleCat ℂ G) i) :=
      ⟨fun f g => (isInitialTensorUnitApply (C := FGModuleCat.{0} ℂ) i hi).hom_ext f g⟩
    exact Module.finrank_zero_of_subsingleton
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
theorem finrank_tensor_sing (a b k : Additive G) :
    Module.finrank ℂ ((sing a ⊗ sing b : GrFGModuleCat ℂ G) k) =
      if k = a + b then 1 else 0 := by
  haveI : Fintype ((fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {k}) := Fintype.ofFinite _
  have hsum (q : ((fun p : Additive G × Additive G => p.1 + p.2) ⁻¹' {k})) :
      Module.finrank ℂ ((sing a q.1.1 ⊗ sing b q.1.2 : FGModuleCat.{0} ℂ)) =
        (if q.1.1 = a then 1 else 0) * (if q.1.2 = b then 1 else 0) := by
    rw [finrank_tensor, finrank_sing, finrank_sing]
  refine (finrank_coproduct _).trans ((Finset.sum_congr rfl fun q _ => hsum q).trans ?_)
  split_ifs with hk
  · rw [Fintype.sum_eq_single ⟨(a, b), by simp [hk]⟩]
    · simp
    · rintro ⟨⟨i, j⟩, hij⟩ hne
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hne
      by_cases hi : i = a
      · simp [hi, show j ≠ b from fun hj => hne ⟨hi, hj⟩]
      · simp [hi]
  · refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, hij⟩ _ => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hij
    by_cases hi : i = a
    · have hj : j ≠ b := fun hj => hk (by rw [← hij, hi, hj])
      simp [hi, hj]
    · simp [hi]

/-- The fusion rule `V_a ⊗ V_b ≅ V_{a+b}`. -/
noncomputable def singTensorIso (a b : Additive G) : sing a ⊗ sing b ≅ sing (a + b) :=
  (nonempty_iso_of_finrank fun k => by
    classical
    rw [finrank_tensor_sing, finrank_sing]).some

theorem braiding_self_of_iso {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {V W : C} (u : V ≅ W) (hW : (β_ W W).hom = 𝟙 _) : (β_ V V).hom = 𝟙 _ := by
  have h := BraidedCategory.braiding_naturality u.hom u.hom
  rw [hW, Category.comp_id] at h
  exact (cancel_mono (u.hom ⊗ₘ u.hom)).1 (by rw [Category.id_comp]; exact h.symm)

theorem braiding_unit_self {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

theorem isZero_tensor_left {V : FGModuleCat.{0} ℂ} (h : IsZero V) (W : FGModuleCat.{0} ℂ) :
    IsZero (V ⊗ W) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_tensorHom_id, h.eq_of_src (𝟙 V) 0,
    MonoidalPreadditive.zero_tensor]

theorem isZero_tensor_right (V : FGModuleCat.{0} ℂ) {W : FGModuleCat.{0} ℂ} (h : IsZero W) :
    IsZero (V ⊗ W) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_tensorHom_id, h.eq_of_src (𝟙 W) 0,
    MonoidalPreadditive.tensor_zero]

/-- The self-braiding of `V_a` is the identity (`β(a, a) = 1`). -/
theorem braiding_sing_self (a : Additive G) : (β_ (sing a) (sing a)).hom = 𝟙 _ := by
  classical
  refine GradedObject.hom_ext _ _ fun k => tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj (sing a) (sing a) i j k h ≫ tensorObjDesc _ = _
  rw [ι_tensorObjDesc]
  by_cases hij : i = a ∧ j = a
  · obtain ⟨rfl, rfl⟩ := hij
    rw [braiding_self_of_iso (V := sing j j) (GradedObject.singleObjApplyIso j _)
      braiding_unit_self]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine IsZero.eq_of_src ?_ _ _
    by_cases hi : i = a
    · exact isZero_tensor_right _ (isZero_of_finrank (by
        rw [finrank_sing, if_neg fun hj => hij ⟨hi, hj⟩]))
    · exact isZero_tensor_left (isZero_of_finrank (by rw [finrank_sing, if_neg hi])) _

/-- `σ_χ` on `Vec_G`: multiplication by `χ(a)` in degree `a`. -/
noncomputable def charAct (χ : Additive G → ℂ) (X : GrFGModuleCat ℂ G) : X ⟶ X :=
  fun i => χ i • 𝟙 (X i)

variable (χ : Additive G → ℂ)

theorem charAct_naturality {X Y : GrFGModuleCat ℂ G} (f : X ⟶ Y) :
    f ≫ charAct χ Y = charAct χ X ≫ f :=
  GradedObject.hom_ext _ _ fun i => by
    change f i ≫ (χ i • 𝟙 (Y i)) = (χ i • 𝟙 (X i)) ≫ f i
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

theorem charAct_of_iso {X Y : GrFGModuleCat ℂ G} (u : X ≅ Y) (c : ℂ)
    (h : charAct χ X = c • 𝟙 X) : charAct χ Y = c • 𝟙 Y :=
  (cancel_epi u.hom).1 (by
    rw [charAct_naturality, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id])

theorem charAct_sing (a : Additive G) : charAct χ (sing a) = χ a • 𝟙 (sing a) := by
  classical
  refine GradedObject.hom_ext _ _ fun i => ?_
  change χ i • 𝟙 (sing a i) = χ a • 𝟙 (sing a i)
  by_cases hi : i = a
  · rw [hi]
  · exact (isZero_of_finrank (by rw [finrank_sing, if_neg hi])).eq_of_src _ _

theorem charAct_unit (h0 : χ 0 = 1) : charAct χ (𝟙_ (GrFGModuleCat ℂ G)) = 𝟙 _ := by
  classical
  refine GradedObject.hom_ext _ _ fun i => ?_
  change χ i • 𝟙 _ = 𝟙 _
  by_cases hi : i = 0
  · rw [hi, h0, one_smul]
  · exact (isInitialTensorUnitApply (C := FGModuleCat.{0} ℂ) i hi).hom_ext _ _

theorem charAct_tensor (hmul : ∀ a b, χ (a + b) = χ a * χ b) (X Y : GrFGModuleCat ℂ G) :
    charAct χ (X ⊗ Y) = charAct χ X ⊗ₘ charAct χ Y := by
  refine GradedObject.hom_ext _ _ fun k => tensorObj_ext _ _ fun i j h => ?_
  change ιTensorObj X Y i j k h ≫ (χ k • 𝟙 _) =
    ιTensorObj X Y i j k h ≫ GradedObject.Monoidal.tensorHom (charAct χ X) (charAct χ Y) k
  rw [ι_tensorHom]
  change _ = ((χ i • 𝟙 (X i)) ⊗ₘ (χ j • 𝟙 (Y j))) ≫ _
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, Category.comp_id]
  congr 1
  rw [← h, hmul]
  try ring

theorem charAct_comp_self (hχ : ∀ a, χ a * χ a = 1) (X : GrFGModuleCat ℂ G) :
    charAct χ X ≫ charAct χ X = 𝟙 X :=
  GradedObject.hom_ext _ _ fun i => by
    change (χ i • 𝟙 (X i)) ≫ (χ i • 𝟙 (X i)) = 𝟙 (X i)
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, hχ, one_smul]

end GradedVec

section GModel

variable {G : Type} [CommGroup G] [Finite G] {D : Type} [Category.{0} D]
  (e : GrFGModuleCat ℂ G ≌ D)

/-- `Vec_G` transported along `e : Vec_G ≌ D`, with its transported symmetric monoidal
structure. -/
abbrev GModel : Type := Monoidal.Transported e

/-- The monoidal forgetful functor `GModel e ⥤ Vec_G`. -/
noncomputable abbrev gdn : GModel e ⥤ GrFGModuleCat ℂ G :=
  (Monoidal.equivalenceTransported e).inverse

/-- The functor `Vec_G ⥤ GModel e`. -/
noncomputable abbrev gup : GrFGModuleCat ℂ G ⥤ GModel e :=
  (Monoidal.equivalenceTransported e).functor

/-- The unit `s ≅ gdn (gup s)` of the equivalence. -/
noncomputable abbrev gunit (s : GrFGModuleCat ℂ G) : s ≅ (gdn e).obj ((gup e).obj s) :=
  (Monoidal.equivalenceTransported e).unitIso.app s

noncomputable instance : Preadditive (GModel e) :=
  .ofFullyFaithful (Monoidal.equivalenceTransported e).fullyFaithfulInverse

instance : (gdn e).Additive :=
  (Monoidal.equivalenceTransported e).symm.fullyFaithfulFunctor.additive_ofFullyFaithful

instance : (gdn e).IsEquivalence := (Monoidal.equivalenceTransported e).isEquivalence_inverse

instance : HasFiniteLimits (GModel e) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (gdn e)⟩

noncomputable instance : Abelian (GModel e) := abelianOfEquivalence (gdn e)

/-- The `ℂ`-module structure on morphisms of `GModel e`, through `gdn e`. -/
noncomputable instance ghomModule (X Y : GModel e) : Module ℂ (X ⟶ Y) :=
  ((Monoidal.equivalenceTransported e).fullyFaithfulInverse.homEquiv (X := X) (Y := Y)).module ℂ

variable {e}

theorem gdn_map_smul {X Y : GModel e} (c : ℂ) (f : X ⟶ Y) :
    (gdn e).map (c • f) = c • (gdn e).map f :=
  (Monoidal.equivalenceTransported e).fullyFaithfulInverse.map_preimage _

theorem gdn_map_injective {X Y : GModel e} {f g : X ⟶ Y} (h : (gdn e).map f = (gdn e).map g) :
    f = g :=
  (Monoidal.equivalenceTransported e).fullyFaithfulInverse.map_injective h

variable (e)

noncomputable instance : Linear ℂ (GModel e) where
  smul_comp _ _ _ _ _ _ := gdn_map_injective (by
    rw [(gdn e).map_comp, gdn_map_smul, gdn_map_smul, (gdn e).map_comp, Linear.smul_comp])
  comp_smul _ _ _ _ _ _ := gdn_map_injective (by
    rw [(gdn e).map_comp, gdn_map_smul, gdn_map_smul, (gdn e).map_comp, Linear.comp_smul])

instance : MonoidalPreadditive (GModel e) where
  whiskerLeft_zero := gdn_map_injective (by
    rw [Functor.Monoidal.map_whiskerLeft, Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero,
      zero_comp, comp_zero, Functor.map_zero])
  zero_whiskerRight := gdn_map_injective (by
    rw [Functor.Monoidal.map_whiskerRight, Functor.map_zero,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, Functor.map_zero])
  whiskerLeft_add f g := gdn_map_injective (by
    rw [Functor.map_add, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerLeft, Functor.map_add, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add])
  add_whiskerRight f g := gdn_map_injective (by
    rw [Functor.map_add, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerRight, Functor.map_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add])

instance : MonoidalLinear ℂ (GModel e) where
  whiskerLeft_smul X _ _ r f := gdn_map_injective (by
    rw [gdn_map_smul, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft,
      gdn_map_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul])
  smul_whiskerRight r _ _ f X := gdn_map_injective (by
    rw [gdn_map_smul, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight,
      gdn_map_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul])

/-- Right duals in `GModel e`, pulled back from `Vec_G` along the monoidal functor `gdn e`. -/
noncomputable instance (X : GModel e) : HasRightDual X where
  rightDual := e.functor.obj ((gdn e).obj X)ᘁ
  exact :=
    letI : ExactPairing ((gdn e).obj X) ((gdn e).obj (e.functor.obj ((gdn e).obj X)ᘁ)) :=
      exactPairingCongrRight (Y' := ((gdn e).obj X)ᘁ) (e.unitIso.app ((gdn e).obj X)ᘁ).symm
    ExactPairing.ofFullyFaithful (gdn e) X (e.functor.obj ((gdn e).obj X)ᘁ)

noncomputable instance : RightRigidCategory (GModel e) where

noncomputable instance : RigidCategory (GModel e) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The trivial ribbon structure on the symmetric category `GModel e`: `θ = 𝟙`. -/
noncomputable instance : RibbonCategory (GModel e) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

/-- `gdn e` on morphisms, as a `ℂ`-linear equivalence. -/
noncomputable def gdnEquiv (X Y : GModel e) :
    (X ⟶ Y) ≃ₗ[ℂ] ((gdn e).obj X ⟶ (gdn e).obj Y) where
  toFun := (gdn e).map
  map_add' _ _ := (gdn e).map_add
  map_smul' := gdn_map_smul
  invFun := (gdn e).preimage
  left_inv _ := (gdn e).preimage_map _
  right_inv _ := (gdn e).map_preimage _

instance simple_gup_sing (a : Additive G) : Simple ((gup e).obj (sing a)) :=
  (simple_obj_iff (gdn e) _).1 (Simple.of_iso (gunit e (sing a)).symm)

instance [Fintype G] : IsFusionCategory ℂ (GModel e) where
  finiteDimensional_hom X Y := Module.Finite.equiv (gdnEquiv e X Y).symm
  exists_iso_biproduct_simple X := by
    obtain ⟨n, g, ⟨u⟩⟩ := exists_iso_biproduct_sing ((gdn e).obj X)
    refine ⟨n, fun j => (gup e).obj (sing (g j)), fun j => inferInstance, ⟨?_⟩⟩
    exact (gdn e).preimageIso (u ≪≫ biproduct.mapIso (fun j => gunit e (sing (g j))) ≪≫
      ((gdn e).mapBiproduct _).symm)
  exists_simple_representatives := by
    refine ⟨Fintype.card (Additive G),
      fun j => (gup e).obj (sing ((Fintype.equivFin _).symm j)), fun X _ => ?_⟩
    haveI := simple_obj (gdn e) X
    obtain ⟨a, ⟨u⟩⟩ := exists_iso_sing_of_simple ((gdn e).obj X)
    refine ⟨Fintype.equivFin _ a, ⟨(gdn e).preimageIso (u ≪≫ gunit e (sing a)) ≪≫
      eqToIso ?_⟩⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
  finrank_end_tensorUnit :=
    (((gdnEquiv e (𝟙_ (GModel e)) (𝟙_ (GModel e))).trans
      (Linear.homCongr ℂ (Functor.Monoidal.εIso (gdn e))
        (Functor.Monoidal.εIso (gdn e))).symm)).finrank_eq.trans finrank_end_unit

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The self-braiding of the simple object of degree `a` is the identity. -/
theorem braiding_gup_sing (a : Additive G) :
    (β_ ((gup e).obj (sing a)) ((gup e).obj (sing a))).hom = 𝟙 _ := by
  refine gdn_map_injective ?_
  rw [Functor.map_braiding, braiding_self_of_iso (gunit e (sing a)).symm (braiding_sing_self _),
    Category.id_comp, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]

/-- `σ_χ` on `GModel e`, pulled back from `charAct χ` along `gdn e`. -/
noncomputable def modelChar (χ : Additive G → ℂ) (hχ : ∀ a, χ a * χ a = 1) :
    𝟭 (GModel e) ≅ 𝟭 (GModel e) :=
  NatIso.ofComponents
    (fun X => (gdn e).preimageIso
      { hom := charAct χ ((gdn e).obj X)
        inv := charAct χ ((gdn e).obj X)
        hom_inv_id := charAct_comp_self χ hχ _
        inv_hom_id := charAct_comp_self χ hχ _ })
    (fun f => gdn_map_injective (by
      simp only [Functor.id_map, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      exact charAct_naturality χ _))

theorem gdn_modelChar_app (χ : Additive G → ℂ) (hχ : ∀ a, χ a * χ a = 1) (X : GModel e) :
    (gdn e).map ((modelChar e χ hχ).hom.app X) = charAct χ ((gdn e).obj X) :=
  (gdn e).map_preimage _

theorem modelChar_app_sing (χ : Additive G → ℂ) (hχ : ∀ a, χ a * χ a = 1) (a : Additive G) :
    (modelChar e χ hχ).hom.app ((gup e).obj (sing a)) = χ a • 𝟙 _ := by
  refine gdn_map_injective ?_
  rw [gdn_modelChar_app, gdn_map_smul, CategoryTheory.Functor.map_id]
  exact charAct_of_iso χ (gunit e (sing a)) (χ a) (charAct_sing χ a)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
theorem isMonoidal_modelChar (χ : Additive G → ℂ) (hχ : ∀ a, χ a * χ a = 1) (h0 : χ 0 = 1)
    (hmul : ∀ a b, χ (a + b) = χ a * χ b) : NatTrans.IsMonoidal (modelChar e χ hχ).hom where
  unit := by
    refine gdn_map_injective ?_
    simp only [Functor.LaxMonoidal.id_ε, Category.id_comp, gdn_modelChar_app, Functor.id_obj]
    rw [charAct_of_iso χ (Functor.Monoidal.εIso (gdn e)) 1 (by rw [charAct_unit χ h0, one_smul]),
      one_smul, CategoryTheory.Functor.map_id]
  tensor X Y := by
    refine gdn_map_injective ?_
    simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id, Functor.id_obj]
    rw [gdn_modelChar_app, Functor.Monoidal.map_tensor, gdn_modelChar_app, gdn_modelChar_app,
      ← charAct_tensor χ hmul, ← charAct_naturality, Functor.Monoidal.δ_μ_assoc]

end GModel

/-- The pre-metric group `(ℤ/2, q = 1)`: `C(ℤ/2, 1) = C_β` for the bicharacter `β = 1`. -/
abbrev zmodTwoPreMetric : PreMetricGroup.{0} ℂˣ where
  carrier := ZMod 2
  form := 0

theorem toMul_form_zmodTwo (g : zmodTwoPreMetric.carrier) :
    ((Additive.toMul (zmodTwoPreMetric.form g) : ℂˣ) : ℂ) = 1 := by
  have h : zmodTwoPreMetric.form g = 0 := rfl
  rw [h, toMul_zero, Units.val_one]

/-- `Vec_{ℤ/2} ≌ Π_{ℤ/2} SmallModel(Vec_ℂ)`, a small model. -/
noncomputable abbrev z2Equiv : GrFGModuleCat ℂ (Multiplicative (ZMod 2)) ≌
    (Additive (Multiplicative (ZMod 2)) → SmallModel.{0} (FGModuleCat.{0} ℂ)) :=
  Equivalence.pi fun _ => equivSmallModel _

/-- `Vec_{ℤ/2}` (made small), with symmetric braiding and trivial twist. -/
abbrev VecZ2 : Type := GModel z2Equiv

/-- The degree `g ∈ ℤ/2` as an index of `Vec_{ℤ/2}`. -/
def deg (g : ZMod 2) : Additive (Multiplicative (ZMod 2)) :=
  Additive.ofMul (Multiplicative.ofAdd g)

/-- The simple object of `Vec_{ℤ/2}` in degree `g`. -/
noncomputable abbrev z2Obj (g : ZMod 2) : VecZ2 := (gup z2Equiv).obj (sing (deg g))

theorem zmodTwo_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem zmodTwo_one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

/-- The sign character `χ(g) = (-1)^g` of `ℤ/2`. -/
noncomputable def signChar : AddChar (ZMod 2) ℂ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := if_pos rfl
  map_add_eq_mul' a b := by
    rcases zmodTwo_eq a with rfl | rfl <;> rcases zmodTwo_eq b with rfl | rfl <;>
      simp [zmodTwo_one_add_one]

theorem signChar_apply (x : ZMod 2) : signChar x = if x = 0 then 1 else -1 := rfl

theorem signChar_mul_self (a : ZMod 2) : signChar a * signChar a = 1 := by
  rw [signChar_apply]
  split_ifs <;> norm_num

/-- The sign character on the degrees of `Vec_{ℤ/2}`. -/
noncomputable def signDeg (a : Additive (Multiplicative (ZMod 2))) : ℂ :=
  signChar (Multiplicative.toAdd (Additive.toMul a))

end FusionCategoryPrep

namespace DiscConfiguration

open FusionCategoryPrep

/-- `n` disjoint unit discs in the interior of the half-plane, the `i`-th centred at `(2, 3i)`.
Catalogue: qt-def-framed-braid-group. -/
noncomputable def halfPlaneDiscsPrep (n : ℕ) : DiscConfiguration (EuclideanHalfSpace 2) n where
  disc i := discMap (3 * (i : ℕ))
  isEmbedding i := isEmbedding_discMap _
  disjoint i j hij := by
    dsimp only
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) hw
    simp only [discMap_one] at h
    have hz := abs_le.mp (abs_im_le z)
    have hw' := abs_le.mp (abs_im_le w)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
      linarith
  disjoint_boundary i := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hb
    rw [mem_boundary_iff, discMap_zero] at hb
    have := (abs_le.mp ((Complex.abs_re_le_norm (z : ℂ)).trans
      (mem_closedBall_zero_iff.mp z.2))).1
    linarith

/-- Walker's framed braid group setting with two points: two disjoint parametrised unit discs,
centred at `(2, 0)` and `(2, 3)`, in the interior of the half-plane surface
`EuclideanHalfSpace 2`.
Catalogue: qt-def-framed-braid-group. -/
noncomputable def halfPlaneTwoDiscs_prepWitness : DiscConfiguration (EuclideanHalfSpace 2) 2 :=
  halfPlaneDiscsPrep 2

end DiscConfiguration

namespace DiscConfiguration

open FusionCategoryPrep

/-- The swap `b ↦ !b` of the discrete two-point space `Bool`, as a homeomorphism. -/
def boolSwapHomeo : Bool ≃ₜ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Catalogue: qt-def-framed-braid-group. -/
theorem isIsotopicToOne_bool :
    Homeomorph.IsIsotopicToOne (⊤ : Subgroup (Bool ≃ₜ Bool)) 1 ∧
      ¬ Homeomorph.IsIsotopicToOne (⊤ : Subgroup (Bool ≃ₜ Bool)) ⟨boolSwapHomeo, trivial⟩ := by
  refine ⟨⟨fun _ => 1, continuous_snd, rfl, rfl, fun _ => trivial⟩, ?_⟩
  rintro ⟨F, hF, h0, h1, -⟩
  have hc : Continuous fun t : unitInterval => F t true :=
    hF.comp (continuous_id.prodMk continuous_const)
  have h := PreconnectedSpace.constant inferInstance hc (x := 1) (y := 0)
  change F 1 true = F 0 true at h
  rw [h1, h0] at h
  exact Bool.false_ne_true h

/-- With no discs there is exactly one configuration: every `D : DiscConfiguration Y 0` is
`empty Y` (`Y` the half-plane). The value of `empty` is forced, so no junk value of its type
differs from it.
Catalogue: qt-def-framed-braid-group. -/
theorem eq_empty_halfPlane (D : DiscConfiguration (EuclideanHalfSpace 2) 0) :
    D = empty (EuclideanHalfSpace 2) := by
  cases D
  unfold empty
  congr 1
  funext i
  exact i.elim0

/-- The shear `(x₀, x₁) ↦ (x₀, x₁ + x₀)` of the half-plane; it fixes the boundary `x₀ = 0`. -/
noncomputable def halfPlaneShear : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨p.1 + p.1 0 • EuclideanSpace.single 1 1, by simpa using p.2⟩
  invFun p := ⟨p.1 - p.1 0 • EuclideanSpace.single 1 1, by simpa using p.2⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The translation `(x₀, x₁) ↦ (x₀, x₁ + 1)` of the half-plane; it moves every boundary point. -/
noncomputable def halfPlaneShift : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨p.1 + EuclideanSpace.single 1 1, by simpa using p.2⟩
  invFun p := ⟨p.1 - EuclideanSpace.single 1 1, by simpa using p.2⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- On the half-plane with no discs, `homeoSubgroup` is neither `⊥` nor `⊤`: the shear
`(x₀, x₁) ↦ (x₀, x₁ + x₀)` lies in it and is not `1`, while the translation
`(x₀, x₁) ↦ (x₀, x₁ + 1)` moves the boundary point `0` and does not lie in it.
Catalogue: qt-def-framed-braid-group. -/
theorem homeoSubgroup_empty_halfPlane :
    halfPlaneShear ∈ homeoSubgroup (empty (EuclideanHalfSpace 2)) ∧ halfPlaneShear ≠ 1 ∧
      halfPlaneShift ∉ homeoSubgroup (empty (EuclideanHalfSpace 2)) := by
  refine ⟨⟨fun y hy => Subtype.ext ?_, 1, fun _ => false, fun i => i.elim0⟩, fun h => ?_,
    fun h => ?_⟩
  · rw [mem_boundary_iff] at hy
    change y.1 + y.1 0 • EuclideanSpace.single 1 1 = y.1
    rw [hy, zero_smul, add_zero]
  · have h1 := congrArg (fun f : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 =>
      (f ⟨EuclideanSpace.single 0 1, by simp⟩).1 1) h
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 • EuclideanSpace.single 1 1).ofLp 1 =
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 at h1
    simp at h1
  · obtain ⟨hb, -⟩ := h
    have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1)
      (hb ⟨0, le_refl _⟩ ((mem_boundary_iff _).2 rfl))
    change ((0 : EuclideanSpace ℝ (Fin 2)) + EuclideanSpace.single 1 1).ofLp 1 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 at h1
    simp at h1

end DiscConfiguration

namespace CategoryTheory.MonoidalCategory

open Limits

/-- The unit isomorphism `𝟙 ≅ 𝟙 ⊗ 𝟙 ⊗ 𝟙` of `Vec_ℂ`, an element of `E^𝟙_{𝟙𝟙𝟙}`. -/
noncomputable def vecUnitTripleIso :
    𝟙_ (FGModuleCat.{0} ℂ) ≅ 𝟙_ (FGModuleCat.{0} ℂ) ⊗ 𝟙_ (FGModuleCat.{0} ℂ) ⊗ 𝟙_ _ :=
  (λ_ (𝟙_ _)).symm ≪≫ whiskerLeftIso (𝟙_ _) (λ_ (𝟙_ _)).symm

/-- In `Vec_ℂ` the triple fusion space `E^𝟙_{𝟙𝟙𝟙} = Hom(𝟙, 𝟙 ⊗ 𝟙 ⊗ 𝟙)` has two distinct elements,
the unit isomorphism and `0` (its dimension is `N_{𝟙𝟙}^𝟙 N_{𝟙𝟙}^𝟙 = 1`): it is neither the empty
nor the one-point type.
Catalogue: qt-con-triple-fusion-space-e-r-ijm-and-its-double-braiding-eigenval. -/
theorem nontrivial_tripleFusionSpace_unit :
    Nontrivial (TripleFusionSpace (𝟙_ (FGModuleCat.{0} ℂ)) (𝟙_ (FGModuleCat.{0} ℂ))
      (𝟙_ (FGModuleCat.{0} ℂ)) (𝟙_ (FGModuleCat.{0} ℂ))) := by
  refine ⟨⟨vecUnitTripleIso.hom, 0, fun h => ?_⟩⟩
  have h1 : 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = 0 := by
    rw [← vecUnitTripleIso.hom_inv_id, h, zero_comp]
  have h2 := FusionCategoryPrep.finrank_eq_zero_of_isZero ((IsZero.iff_id_eq_zero _).2 h1)
  rw [FusionCategoryPrep.finrank_unit] at h2
  exact one_ne_zero h2

end CategoryTheory.MonoidalCategory

namespace QuantumGroupFusionCategoryRouteModels

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.FusionExamplesSanity.SemionPrep
open CategoryTheory.FusionExamplesSanity.SemionPrep.SMat
open CategoryTheory.FusionExamplesSanity.Level1Prep

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The Kauffman twist on `ℤ/2`, as an exponent of `i`: `θ_1 = i³ = −i`, `θ_0 = 1`. -/
def ktw (x : ZMod 2) : ZMod 4 := if x = 1 then 3 else 0

/-- The Kauffman twist `θ_X`, `e_a ↦ (−i)^{deg a} e_a`: the semion twist times `(−1)^{deg}`. -/
def ktwistIso (X : SMat) : X ≅ X :=
  spermIso (X := X) (Y := X) id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun a => ktw (X.deg a)) (fun a => -ktw (X.deg a)) (fun _ => add_neg_cancel _)
    (fun _ => neg_add_cancel _)

/-- The matrix of the Kauffman twist. -/
theorem ktwistIso_hom_v (X : SMat) :
    v (ktwistIso X).hom = HMat.sperm (X := X.X) id (fun a => ktw (X.deg a)) := rfl

/-- The Kauffman twist is natural. -/
theorem ktwist_naturality {X Y : SMat} (f : X ⟶ Y) :
    f ≫ (ktwistIso Y).hom = (ktwistIso X).hom ≫ f := hom_ext' (by
  rw [comp_v, comp_v, ktwistIso_hom_v, ktwistIso_hom_v]
  ext a b
  rw [HMat.comp_sperm_apply _ _root_.id _root_.id (fun _ => rfl) (fun _ => rfl),
    HMat.sperm_comp_apply]
  simp only [id_eq]
  by_cases h : X.deg a = Y.deg b
  · rw [h]; ring
  · simp [hom_zero f h])

/-- The balance equation `θ_{X ⊗ Y} = c_{Y,X} c_{X,Y} (θ_X ⊗ θ_Y)` for the Kauffman twist; on
`V_1 ⊗ V_1` it reads `1 = i² (−i)²`. -/
theorem ktwist_tensor (X Y : SMat) :
    (ktwistIso (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((ktwistIso X).hom ⊗ₘ (ktwistIso Y).hom) := hom_ext' (by
  simp only [comp_v, tensorHom_v, ktwistIso_hom_v, braiding_hom_v, HMat.kron_sperm,
    HMat.sperm_comp_sperm]
  refine HMat.sperm_eq (fun _ => rfl) fun ⟨a, b⟩ => ?_
  simp only [tensor_deg, _root_.Prod.swap]
  generalize X.deg a = x
  generalize Y.deg b = y
  induction x using zmod_two_cases <;> induction y using zmod_two_cases <;> rfl)

/-- The ribbon condition `θ_{X*} = (θ_X)*` for the Kauffman twist. -/
theorem ktwist_rightDual (X : SMat) : (ktwistIso Xᘁ).hom = (ktwistIso X).homᘁ := hom_ext' (by
  simp only [rightAdjointMate, comp_v, whiskerLeft_v, whiskerRight_v, associator_inv_v,
    rightUnitor_inv_v, leftUnitor_hom_v, coev_v, ev_v, ktwistIso_hom_v]
  ext b a
  simp only [HMat.comp_apply, HMat.kron_apply, cup_apply, cap_apply, HMat.id_apply, HMat.sperm,
    sum_tensor, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ipow_zero]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq']
  by_cases h : b = a
  · subst h
    simp
  · simp [h])

/-- The semion category `Vec_{ℤ/2}^ω` (objects of `SMat`: `ω(1,1,1) = −1`, braiding
`c(1,1) = i`) with the other ribbon structure, the Kauffman twist `θ_1 = −i`. -/
def KSMat : Type 1 := SMat

/-- The category structure of `SMat`. -/
scoped instance : Category.{1} KSMat := inferInstanceAs (Category.{1} SMat)
/-- The additive structure of `SMat`. -/
scoped instance : Preadditive KSMat := inferInstanceAs (Preadditive SMat)
/-- The `ℂ`-linear structure of `SMat`. -/
scoped instance : Linear ℂ KSMat := inferInstanceAs (Linear ℂ SMat)
/-- The abelian structure of `SMat`. -/
scoped instance : Abelian KSMat := inferInstanceAs (Abelian SMat)
/-- The monoidal structure of `SMat` (associator sign `ω(1,1,1) = −1`). -/
scoped instance : MonoidalCategory KSMat := inferInstanceAs (MonoidalCategory SMat)
/-- The tensor product of `SMat` is additive. -/
scoped instance : MonoidalPreadditive KSMat := inferInstanceAs (MonoidalPreadditive SMat)
/-- The tensor product of `SMat` is `ℂ`-linear. -/
scoped instance : MonoidalLinear ℂ KSMat := inferInstanceAs (MonoidalLinear ℂ SMat)
/-- The braiding of `SMat`, `c(1,1) = i`. -/
scoped instance : BraidedCategory KSMat := inferInstanceAs (BraidedCategory SMat)
/-- The duals of `SMat`. -/
scoped instance : RigidCategory KSMat := inferInstanceAs (RigidCategory SMat)
/-- `SMat` is a fusion category. -/
scoped instance : IsFusionCategory ℂ KSMat := inferInstanceAs (IsFusionCategory ℂ SMat)
/-- The unit of `SMat` is absolutely simple. -/
scoped instance : IsAbsolutelySimple ℂ (𝟙_ KSMat) :=
  inferInstanceAs (IsAbsolutelySimple ℂ (𝟙_ SMat))

/-- The Kauffman twist `θ_1 = −i` on `SMat`, as a balanced structure (not an instance). -/
@[reducible] def kBalanced : BalancedCategory SMat where
  twist X := ktwistIso X
  twist_naturality f := ktwist_naturality f
  twist_tensor X Y := ktwist_tensor X Y

/-- The Kauffman twist `θ_1 = −i` on `SMat` is a ribbon structure (not an instance). -/
@[reducible] def kRibbon : RibbonCategory SMat where
  toBalancedCategory := kBalanced
  twist_rightDual X := ktwist_rightDual X

/-- The Kauffman ribbon structure `θ_1 = −i` of `KSMat`. -/
scoped instance : RibbonCategory KSMat := kRibbon

/-- The simple object `V_g` of `KSMat`: a line in degree `g`. -/
abbrev kV (g : ZMod 2) : KSMat := simpleObj g

/-- The matrix of the Kauffman twist, through `kRibbon`. -/
theorem kRibbon_twist_hom_v (X : SMat) :
    v (@BalancedCategory.twist SMat _ _ _ kRibbon.toBalancedCategory X).hom =
      HMat.sperm (X := X.X) id (fun a => ktw (X.deg a)) := rfl

/-- The loop `dim V_g` of the Kauffman ribbon structure on `SMat`: `i^{3g + g + 2g}`. -/
theorem kdim_simpleObj (g : ZMod 2) :
    v (@RibbonCategory.dim SMat _ _ _ _ kRibbon (simpleObj g)) PUnit.unit PUnit.unit =
      ipow (ktw g + braid g g + omega g g g) := by
  simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, comp_v, whiskerLeft_v,
    whiskerRight_v, associator_inv_v, rightUnitor_inv_v, leftUnitor_hom_v, coev_v, ev_v,
    kRibbon_twist_hom_v, braiding_hom_v]
  simp only [HMat.comp_apply, HMat.kron_apply, cup_apply, cap_apply, HMat.id_apply, HMat.sperm,
    sum_tensor, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ipow_zero]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq']
  simp only [← ipow_add]
  congr 1
  induction g using zmod_two_cases <;> rfl

/-- The quantum dimension of `V_g` in `KSMat`: `1` for `g = 0`, `−1` for `g = 1`. -/
theorem kqdim_simpleObj (g : ZMod 2) :
    RibbonCategory.qdim ℂ (kV g) = if g = 1 then -1 else 1 := by
  have h : RibbonCategory.qdim ℂ (kV g) =
      IsAbsolutelySimple.scalar ℂ (@RibbonCategory.dim SMat _ _ _ _ kRibbon (simpleObj g)) :=
    rfl
  rw [h, scalar_eq, kdim_simpleObj]
  induction g using zmod_two_cases
  · simp [ktw, braid, omega, ipow]
  · rw [if_pos rfl, ipow, show (ktw 1 + braid 1 1 + omega 1 1 1 : ZMod 4).val = 2 from rfl]
    exact Complex.I_sq

/-- The twist of `V_g` in `KSMat` is the scalar `i^{ktw g}`. -/
theorem ktwist_kV (g : ZMod 2) (c : ℂ) (h : ipow (ktw g) = c) :
    (BalancedCategory.twist (kV g)).hom = c • 𝟙 (kV g) := by
  change (ktwistIso (simpleObj g)).hom = (c • 𝟙 (simpleObj g) : simpleObj g ⟶ simpleObj g)
  exact hom_ext' (HMat.hom_ext fun a b => by
    cases a; cases b
    rw [ktwistIso_hom_v, smul_v, id_v, HMat.smul_apply, HMat.id_apply]
    simp [HMat.sperm, h])

/-- `A = e^{πi/6}`: `A⁴ = e^{2πi/3}` is a primitive cube root of unity (level `k = 1`). -/
def kA : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _)

/-- `(A : ℂ)ⁿ = e^{nπi/6}`. -/
theorem kA_pow (n : ℕ) : (kA : ℂ) ^ n = Complex.exp (n * (Real.pi * Complex.I / 6)) := by
  rw [kA, Units.val_mk0, ← Complex.exp_nat_mul]

/-- `A⁴ = e^{2πi/3}` is a primitive `(1 + 2)`-th root of unity. -/
theorem isPrimitiveRoot_kA_pow_four : IsPrimitiveRoot (kA ^ 4) (1 + 2) := by
  rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val, kA_pow]
  convert Complex.isPrimitiveRoot_exp 3 (by norm_num) using 2
  push_cast
  ring

/-- `A³ = e^{πi/2} = i`. -/
theorem kA_pow_three : (kA : ℂ) ^ 3 = Complex.I := by
  rw [kA_pow]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- `[2]_{A²} = A² + A⁻² = 2 cos(π/3) = 1`. -/
theorem balancedInt_kA_sq_two : balancedInt (kA ^ 2) (((1 : ℕ) : ℤ) + 1) = 1 := by
  have h2 : (((1 : ℕ) : ℤ) + 1) = 2 := rfl
  rw [h2, balancedInt, show (2 : ℤ).sign = 1 from rfl, show (2 : ℤ).natAbs = 2 from rfl]
  simp only [Int.cast_one, Nat.cast_ofNat, Int.reduceSub, Units.val_zpow_eq_zpow_val,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, mul_zero,
    sub_zero, zpow_ofNat, pow_one, Nat.cast_one, mul_one, zpow_neg, one_mul,
    Units.val_pow_eq_pow_val]
  rw [kA_pow, ← Complex.exp_neg]
  have e1 : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 6) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h := Complex.two_cos ((Real.pi / 3 : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, Real.cos_pi_div_three, neg_mul] at h
  rw [e1, ← h]
  push_cast
  ring

/-- Each `V_g` is simple. -/
theorem simple_kV (g : ZMod 2) : Simple (kV g) := simple_simpleObj g

end

end QuantumGroupFusionCategoryRouteModels
