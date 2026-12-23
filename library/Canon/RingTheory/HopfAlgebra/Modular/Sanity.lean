import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Canon.Lemmas.Hopf.IsRibbonOfAntipode
import Canon.RingTheory.HopfAlgebra.Modular
import Canon.RingTheory.HopfAlgebra.Modular.Widening.ExampleGlobalDimensionTwo
import Canon.RingTheory.HopfAlgebra.Representation.Pivotal
import Canon.Lemmas.RingTheory.HopfAlgebra.LabelMultiplicity
import Canon.Lemmas.RingTheory.HopfAlgebra.RMatrixUnit
import Canon.Lemmas.Hopf.BicharacterRMatrix
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.RingTheory.HopfAlgebra.CharacterFusion
import Canon.Lemmas.RingTheory.HopfAlgebra.GoodSubsemigroup

/-!
Tests for the good/bad decomposition axiom (8.8) of a modular Hopf algebra, on the group algebra
`ℚ[ℤ/2]` with the pivotal element `1`, and for the duality axiom (8.7) and the label sets it is
stated for, on the same algebra with the pivotal elements `1` and `σ`.
The labels of a modular Hopf algebra are a label set of modular functors.
The third part states the axiom (8.8) with multiplicities `N a` for a label set and in a ribbon
structure, and computes them on `ℚ[ℤ/2]` with the pivotal element
`σ`; it includes the fusion rule, the multiplicities of the labels in the tensor product of two
labels, computed for `sgn ⊗ sgn`.
The last part tests ribbon structures: the two legs of the `R`-matrix are multiplicative on
characters, `(ε ⊗ id) R = 1`, the inverse of `R` is `(S ⊗ id) R`, the Yang–Baxter equation
`R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` holds, and `ℚ[ℤ/2]` carries a ribbon
structure with the `R`-matrix `½ (1 ⊗ 1 + σ ⊗ 1 + 1 ⊗ σ - σ ⊗ σ)`, while `σ ⊗ σ` is not an
`R`-matrix.  A ribbon structure is an `R`-matrix with a ribbon element in the sense of
`HopfAlgebra.IsRibbon` and a pivotal element `g` with `g v = u`; the functions on `ℤ/3` with the
bicharacter `ω^{xy}` give one whose monodromy `R₂₁ R` is not `1`.
-/

namespace HopfAlgebra.GoodBadSanity

open GoodBadSignExample

/-- The two labels `1` and `sgn` of `ℚ[ℤ/2]` are different. -/
theorem card_signLabels : signLabels.card = 2 :=
  GoodBadSignExample.card_signLabels

/-- The axiom holds for `ℚ[ℤ/2]` with the labels `{1, sgn}`: every representation is a sum of
copies of `1` and `sgn`, all of them good, and the bad part is zero. -/
theorem hasGoodBadDecomposition_signLabels : HasGoodBadDecomposition pivotalOne signLabels :=
  GoodBadSignExample.hasGoodBadDecomposition_signLabels

/-- The axiom fails for `ℚ[ℤ/2]` with the labels `{1, 1 ⊕ sgn}`: the regular representation
`1 ⊕ sgn` is in `R(L)` but is neither good nor a sum of a good and a bad part. -/
theorem not_hasGoodBadDecomposition_nearMissLabels :
    ¬ HasGoodBadDecomposition pivotalOne nearMissLabels :=
  GoodBadSignExample.not_hasGoodBadDecomposition_nearMissLabels

/-- Under the axiom every label lies in the good part of `R(L)`. -/
theorem toSkeleton_mem_goodPart {k : Type*} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    {g : PivotalElement k U} {L : Finset (FDRep k U)} (h : HasGoodBadDecomposition g L)
    {a : FDRep k U} (ha : a ∈ L) :
    (FDRep.classOf a) ∈
      (insert 0 (RepresentationSemiring.goodSubsemigroup g (RepresentationSemiring.closure L) : Set _)) := by
  rw [h.1]
  exact Set.mem_sInter.2 fun _ hS => hS.2.1 a ha

/-- Under the axiom the good part `x_G` of an element of `R(L)` is well defined. -/
theorem goodPart_unique {k : Type*} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    {g : PivotalElement k U} {L : Finset (FDRep k U)} (h : HasGoodBadDecomposition g L)
    {x y y' z z' : Hopf.RepSemiring.Carrier k U} (hx : x ∈ RepresentationSemiring.closure L)
    (hy : y ∈ (insert 0 (RepresentationSemiring.goodSubsemigroup g (RepresentationSemiring.closure L) : Set _)))
    (hz : z ∈ RepresentationSemiring.badPart g (RepresentationSemiring.closure L))
    (hy' : y' ∈ (insert 0 (RepresentationSemiring.goodSubsemigroup g (RepresentationSemiring.closure L) : Set _)))
    (hz' : z' ∈ RepresentationSemiring.badPart g (RepresentationSemiring.closure L))
    (e : x = y + z) (e' : x = y' + z') : y = y' ∧ z = z' := by
  obtain ⟨p, -, hp⟩ := h.2 x hx
  have h1 := hp (y, z) ⟨hy, hz, e⟩
  have h2 := hp (y', z') ⟨hy', hz', e'⟩
  exact ⟨congrArg Prod.fst (h1.trans h2.symm), congrArg Prod.snd (h1.trans h2.symm)⟩

end HopfAlgebra.GoodBadSanity

namespace HopfAlgebra.DualityIsosSanity

open GoodBadSignExample GlobalDimensionSignExample CategoryTheory

/-- The antipode of `ℚ[ℤˣ]` is the identity: a unit of `ℤ` is its own inverse. -/
theorem antipode_eq_self (x : SignAlgebra) : antipode ℚ x = x := by
  induction x using MonoidAlgebra.induction_on with
  | of m => simp [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single, Int.units_inv_eq_self]
  | add x y hx hy => rw [map_add, hx, hy]
  | smul r x hx => rw [map_smul, hx]

/-- The dual of a character of `ℚ[ℤˣ]` is that character: `φ ↦ φ 1`. -/
noncomputable def dualCharRepIso (χ : SignAlgebra →ₐ[ℚ] ℚ) :
    FDRep.dual (charRep χ ℚ) ≅ charRep χ ℚ :=
  isoOfLinearEquiv (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ) fun a =>
    LinearMap.ext fun φ : Module.Dual ℚ ℚ => by
      change φ (χ (antipode ℚ a) • (1 : ℚ)) = χ a • φ (1 : ℚ)
      rw [antipode_eq_self]
      exact map_smul φ (χ a) (1 : ℚ)

theorem dualCharRepIso_hom_apply (χ : SignAlgebra →ₐ[ℚ] ℚ) (φ : Module.Dual ℚ ℚ) :
    (dualCharRepIso χ).hom.toLinearMap φ = φ 1 :=
  rfl

/-- The form `(φ, ψ) ↦ φ (w ψ)` of the duality isomorphism of a character is symmetric. -/
theorem dualCharRepIso_symm (χ : SignAlgebra →ₐ[ℚ] ℚ) (φ ψ : Module.Dual ℚ ℚ) :
    φ ((dualCharRepIso χ).hom.toLinearMap ψ) = ψ ((dualCharRepIso χ).hom.toLinearMap φ) :=
  calc φ (ψ 1) = φ (ψ 1 • (1 : ℚ)) := by rw [smul_eq_mul, mul_one]
    _ = ψ 1 • φ 1 := map_smul φ _ _
    _ = φ 1 • ψ 1 := by rw [smul_eq_mul, smul_eq_mul, mul_comm]
    _ = ψ (φ 1 • (1 : ℚ)) := (map_smul ψ _ _).symm
    _ = ψ (φ 1) := by rw [smul_eq_mul, mul_one]

/-- The label set `{1, sgn}` of `ℚ[ℤ/2]` with the identity involution: both labels are
self-dual. -/
noncomputable def signModularLabels : ModularLabels ℚ SignAlgebra where
  labels := signLabels
  isSimpleModule a ha := by
    classical
    rw [signLabels, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact isSimpleModule_charRep (Bialgebra.counitAlgHom ℚ SignAlgebra)
    · exact isSimpleModule_charRep sign
  eq_of_iso a ha b hb := by
    classical
    rw [signLabels, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun _ => rfl
    · exact fun ⟨e⟩ => (trivial_ne_sgnRep ((FDRep.classOf_eq_classOf_iff
        (X := FDRep.trivial (k := ℚ) (U := SignAlgebra) ℚ) (Y := sgnRep)).2 ⟨e⟩)).elim
    · exact fun ⟨e⟩ => (trivial_ne_sgnRep ((FDRep.classOf_eq_classOf_iff
        (X := FDRep.trivial (k := ℚ) (U := SignAlgebra) ℚ) (Y := sgnRep)).2 ⟨e.symm⟩)).elim
    · exact fun _ => rfl
  trivial_mem := by
    classical
    rw [signLabels]
    exact Finset.mem_insert_self _ _
  hat := id
  hat_involutive := fun _ => rfl
  hat_trivial := rfl

/-- Each label of `ℚ[ℤ/2]` is a character, so it has the duality isomorphism `φ ↦ φ 1`; the one
of the trivial label is that of the unit. -/
theorem exists_dualIso_of_mem_signLabels (a : FDRep ℚ SignAlgebra) (ha : a ∈ signLabels) :
    ∃ w : FDRep.dual a ≅ a,
      (∀ φ ψ : Module.Dual ℚ a, φ (w.hom.toLinearMap ψ) = ψ (w.hom.toLinearMap φ)) ∧
      ∀ h : a = FDRep.trivial ℚ, ∀ φ : Module.Dual ℚ ℚ,
        (eqToHom (congrArg FDRep.dual h.symm) ≫ w.hom ≫ eqToHom h).toLinearMap φ = φ 1 := by
  classical
  rw [signLabels, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨dualCharRepIso _, dualCharRepIso_symm _, fun _ _ => rfl⟩
  · exact ⟨dualCharRepIso _, dualCharRepIso_symm _, fun h => (trivial_ne_sgnRep' h.symm).elim⟩

/-- The duality axiom holds for `ℚ[ℤ/2]` with the labels `{1, sgn}` and the pivotal element `1`:
`w_a φ = φ 1` on both labels, and the form `(φ, ψ) ↦ φ (w_a ψ)` is symmetric. -/
theorem hasDualityIsos_pivotalOne : signModularLabels.HasDualityIsos pivotalOne := by
  choose w hw using fun a : signModularLabels.labels => exists_dualIso_of_mem_signLabels a.1 a.2
  refine ⟨w, fun φ => (hw ⟨_, signModularLabels.trivial_mem⟩).2 rfl φ, fun a φ ψ => ?_⟩
  change φ ((w a).hom.toLinearMap ψ) = ψ (a.1.ρ 1 ((w a).hom.toLinearMap φ))
  rw [map_one]
  exact (hw a).1 φ ψ

/-- The duality axiom fails for `ℚ[ℤ/2]` with the labels `{1, sgn}` and the pivotal element `σ`:
on the sign label the identity of Figure 38 reads `φ (w ψ) = -ψ (w φ)`, and a one-dimensional
space has no nondegenerate alternating form. -/
theorem not_hasDualityIsos_pivotalSigma : ¬ signModularLabels.HasDualityIsos pivotalSigma := by
  rintro ⟨w, -, h⟩
  have hs : sgnRep ∈ signModularLabels.labels := by
    classical
    change sgnRep ∈ signLabels
    rw [signLabels]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h1 := h ⟨sgnRep, hs⟩ LinearMap.id LinearMap.id
  change ((w ⟨sgnRep, hs⟩).hom.toLinearMap LinearMap.id : ℚ) =
    sign sigma • ((w ⟨sgnRep, hs⟩).hom.toLinearMap LinearMap.id : ℚ) at h1
  rw [sign_sigma, neg_one_smul] at h1
  have h0 : (w ⟨sgnRep, hs⟩).hom.toLinearMap LinearMap.id = (0 : ℚ) :=
    (self_eq_neg (G := ℚ)).1 h1
  have h2 : ((w ⟨sgnRep, hs⟩).hom ≫ (w ⟨sgnRep, hs⟩).inv).toLinearMap LinearMap.id =
      (LinearMap.id : Module.Dual ℚ ℚ) := by
    rw [(w ⟨sgnRep, hs⟩).hom_inv_id]
    rfl
  change (w ⟨sgnRep, hs⟩).inv.toLinearMap ((w ⟨sgnRep, hs⟩).hom.toLinearMap LinearMap.id) =
    (LinearMap.id : Module.Dual ℚ ℚ) at h2
  rw [h0] at h2
  have h3 := LinearMap.congr_fun ((map_zero (w ⟨sgnRep, hs⟩).inv.toLinearMap).symm.trans h2)
    (1 : ℚ)
  exact zero_ne_one h3

/-- The set `{sgn}` is not the label set of an MHA: the trivial representation is missing. -/
theorem not_exists_modularLabels_singleton_sgnRep :
    ¬ ∃ L : ModularLabels ℚ SignAlgebra, L.labels = {sgnRep} := by
  rintro ⟨L, hL⟩
  have h := L.trivial_mem
  rw [hL, Finset.mem_singleton] at h
  exact trivial_ne_sgnRep' h

/-- The set `{1, 1 ⊕ sgn}` is not the label set of an MHA: in `1 ⊕ sgn` the first summand is a
proper nonzero subrepresentation, so this label is not irreducible. -/
theorem not_exists_modularLabels_nearMissLabels :
    ¬ ∃ L : ModularLabels ℚ SignAlgebra, L.labels = nearMissLabels := by
  classical
  rintro ⟨L, hL⟩
  have hmem : regRep ∈ L.labels := by
    rw [hL, nearMissLabels]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h := L.isSimpleModule regRep hmem
  let _ := Module.compHom regRep regRep.ρ.toRingHom
  let N : Submodule SignAlgebra regRep :=
    { carrier := {p | (show ℚ × ℚ from p).2 = 0}
      add_mem' := fun {p q} hp hq => by
        change (show ℚ × ℚ from p).2 + (show ℚ × ℚ from q).2 = 0
        rw [hp, hq, add_zero]
      zero_mem' := rfl
      smul_mem' := fun u p hp => by
        change sign u • (show ℚ × ℚ from p).2 = 0
        rw [hp, smul_zero] }
  rcases h.eq_bot_or_eq_top N with hN | hN
  · have h1 : (show regRep from ((1 : ℚ), (0 : ℚ))) ∈ N := rfl
    rw [hN, Submodule.mem_bot] at h1
    have h2 : (1 : ℚ) = 0 := congrArg (fun p : ℚ × ℚ => p.1) h1
    exact one_ne_zero h2
  · have h1 : (show regRep from ((0 : ℚ), (1 : ℚ))) ∈ N := hN ▸ Submodule.mem_top
    exact one_ne_zero h1

/-- In a label set with two labels the involution is the identity: it fixes `1`, so it cannot
exchange the two labels. -/
theorem hat_eq_self_of_card_eq_two {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    (L : ModularLabels k U) (h : L.labels.card = 2) (a : L.labels) : L.hat a = a := by
  classical
  by_cases ha : a = ⟨_, L.trivial_mem⟩
  · rw [ha]
    exact L.hat_trivial
  · have hb : L.hat a ≠ ⟨_, L.trivial_mem⟩ := fun hb => ha (by
      rw [← L.hat_involutive a, hb, L.hat_trivial])
    obtain ⟨x, y, -, hs⟩ := Finset.card_eq_two.mp h
    have mem : ∀ c : L.labels, c.1 = x ∨ c.1 = y := fun c => by
      have hc : c.1 ∈ ({x, y} : Finset (FDRep k U)) := hs ▸ c.2
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      exact hc
    apply Subtype.ext
    rcases mem a with h1 | h1 <;> rcases mem (L.hat a) with h2 | h2 <;>
      rcases mem ⟨_, L.trivial_mem⟩ with h3 | h3 <;>
      first
      | exact h2.trans h1.symm
      | exact absurd (Subtype.ext (h1.trans h3.symm)) ha
      | exact absurd (Subtype.ext (h2.trans h3.symm)) hb

/-- On the labels `{1, sgn}` of `ℚ[ℤ/2]` the involution of a label set is forced: it is the
identity, as in `signModularLabels`; exchanging `1` and `sgn` is excluded. -/
theorem hat_eq_self_of_labels_eq_signLabels (L : ModularLabels ℚ SignAlgebra)
    (h : L.labels = signLabels) (a : L.labels) : L.hat a = a := by
  classical
  refine hat_eq_self_of_card_eq_two L ?_ a
  rw [h, signLabels, Finset.card_insert_of_notMem, Finset.card_singleton]
  rw [Finset.mem_singleton]
  exact trivial_ne_sgnRep'

/-- **The labels of a modular Hopf algebra are a label set of modular functors**: numbered by a type
`Λ` they make it one in exactly one way, with the trivial representation as the trivial label and
`a ↦ â` as the involution. -/
theorem existsUnique_labelSet {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    (L : ModularLabels k U) {Λ : Type} (e : Λ ≃ L.labels) :
    ∃! S : ModularFunctor.LabelSet Λ,
      e S.one = ⟨_, L.trivial_mem⟩ ∧ ∀ a, e (S.dual a) = L.hat (e a) := by
  refine ⟨⟨fun a => e.symm (L.hat (e a)), fun a => ?_, e.symm ⟨_, L.trivial_mem⟩, ?_⟩,
    ⟨e.apply_symm_apply _, fun a => e.apply_symm_apply _⟩, ?_⟩
  · rw [e.apply_symm_apply, L.hat_involutive, e.symm_apply_apply]
  · rw [e.apply_symm_apply, L.hat_trivial]
  · rintro ⟨dual, dual_dual, one, dual_one⟩ ⟨h₁, h₂⟩
    obtain rfl : one = e.symm ⟨_, L.trivial_mem⟩ := e.injective (h₁.trans (e.apply_symm_apply _).symm)
    obtain rfl : dual = fun a => e.symm (L.hat (e a)) :=
      funext fun a => e.injective ((h₂ a).trans (e.apply_symm_apply _).symm)
    rfl

section PageForm

open MonoidalCategory
open scoped TensorProduct

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- The mate `fᘁ` of a morphism of representations is the transpose of its linear map. -/
theorem rightAdjointMate_toLinearMap {X Y : FDRep k U} (f : X ⟶ Y) :
    (fᘁ).toLinearMap = f.toLinearMap.dualMap :=
  LinearMap.ext fun φ => LinearMap.ext fun y =>
    LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap (rightAdjointMate_comp_evaluation f))
      (φ ⊗ₜ[k] y)

/-- The axiom in the printed form `w_â = ψ_a ∘ (w_a)ˇ`: a family `w` satisfies the identity of
Figure 38 exactly when, for every label `a`, the map `w_â : âˇ ⟶ a` followed by the pivotal
isomorphism `ψ_a⁻¹ : a ⟶ aˇˇ`, `x ↦ (ψ ↦ ψ (g x))`, is the transpose `(w_a)ˇ : âˇ ⟶ aˇˇ`. -/
theorem hasDualityIsos_iff_pivotalStructure (g : PivotalElement k U) (L : ModularLabels k U) :
    L.HasDualityIsos g ↔ ∃ w : ∀ a : L.labels, FDRep.dual a.1 ≅ (L.hat a).1,
      (∀ φ : Module.Dual k k, ((w ⟨_, L.trivial_mem⟩).hom ≫
        eqToHom (congrArg Subtype.val L.hat_trivial)).toLinearMap φ = φ 1) ∧
      ∀ a : L.labels, (w (L.hat a)).hom ≫
        eqToHom (congrArg Subtype.val (L.hat_involutive a)) ≫
          ((FDRep.pivotalStructure g).iso a.1).hom = ((w a).hom)ᘁ := by
  refine exists_congr fun w => and_congr_right fun _ => forall_congr' fun a => ?_
  constructor
  · intro h
    refine FDRep.Hom.ext (LinearMap.ext fun φ => LinearMap.ext fun ψ => ?_)
    rw [rightAdjointMate_toLinearMap]
    exact (h φ ψ).symm
  · intro h φ ψ
    have h' := LinearMap.congr_fun (LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap h) φ) ψ
    rw [rightAdjointMate_toLinearMap] at h'
    exact h'.symm

end PageForm

end HopfAlgebra.DualityIsosSanity

namespace HopfAlgebra.GoodBadSanity

open GoodBadSignExample GlobalDimensionSignExample CategoryTheory

section Multiplicities

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- Setting. In a ribbon structure the pivotal element is `g = u v⁻¹`: the Drinfeld element
`u = Σ S(r') r` times the inverse of the ribbon element `v`.  This is the element that the axiom
is stated for in a modular Hopf algebra. -/
theorem pivotal_eq_drinfeld_mul_inv_ribbon (R : RibbonStructure k U) :
    R.pivotal.val = LinearMap.mul' k U (TensorProduct.map (antipode k) LinearMap.id
      (Algebra.TensorProduct.comm k U U R.rMatrix)) * ((R.ribbon⁻¹ : Uˣ) : U) := by
  rw [← R.pivotal_mul_ribbon, mul_assoc, Units.mul_inv, mul_one]

/-- The class in `R(U)` of the direct sum `⊕_{a ∈ L} N a · a` of `N a` copies of each
member `a` of `L`: the sum, over a list of the members of `L`, of the `N a`-fold sums of the
class of `a`. -/
noncomputable def labelSum (L : Finset (FDRep k U)) (N : L → ℕ) : Hopf.RepSemiring.Carrier k U :=
  List.sum (Finset.univ.toList.map fun a : L => nsmulRec (N a) (FDRep.classOf a.1))

/-- `labelSum` is the finite sum in the commutative monoid `R(U)` of the classes under
direct sum. -/
theorem labelSum_eq (L : Finset (FDRep k U)) :
    labelSum L = RepresentationSemiring.labelSum L := by
  funext N
  have h (n : ℕ) (x : Hopf.RepSemiring.Carrier k U) : nsmulRec n x = n • x := by
    induction n with
    | zero => exact (zero_nsmul x).symm
    | succ n ih => rw [succ_nsmul, ← ih]; rfl
  simp only [labelSum, h]
  exact Finset.sum_map_toList Finset.univ fun a : L => N a • FDRep.classOf a.1

/-- Value. No copies give the zero representation, and one copy of a single member `a` gives the
class of `a`. -/
theorem labelSum_zero_single (L : Finset (FDRep k U)) [DecidableEq L] (a : L) :
    labelSum L 0 = 0 ∧ labelSum L (Pi.single a 1) = FDRep.classOf a.1 := by
  rw [labelSum_eq]
  exact ⟨RepresentationSemiring.labelSum_zero L, RepresentationSemiring.labelSum_single L a⟩

/-- Value. Adding the numbers of copies gives the direct sum. -/
theorem labelSum_add (L : Finset (FDRep k U)) (N N' : L → ℕ) :
    labelSum L (N + N') = labelSum L N + labelSum L N' := by
  rw [labelSum_eq]
  exact RepresentationSemiring.labelSum_add L N N'

/-- The axiom in the form with multiplicities, for a label set `L` (irreducible, pairwise
non-isomorphic labels): the good part of `R(L)` consists of the classes of the direct sums
`⊕_{a ∈ L} N a · a`, and every `x` in `R(L)` is `(⊕_{a ∈ L} N a · a) ⊕ x_B` for uniquely
determined numbers `N a` and a uniquely determined bad `x_B`.  The direct sum of `N a` copies of
each label is `labelSum`; that the numbers are determined by the class is Schur's lemma. -/
theorem hasGoodBadDecomposition_iff_multiplicities_of_modularLabels (g : PivotalElement k U)
    (L : ModularLabels k U) :
    HasGoodBadDecomposition g L.labels ↔
      (insert 0 (RepresentationSemiring.goodSubsemigroup g (RepresentationSemiring.closure L.labels) : Set _)) =
        Set.range (labelSum L.labels) ∧
      ∀ x ∈ RepresentationSemiring.closure L.labels,
        ∃! q : (L.labels → ℕ) × Hopf.RepSemiring.Carrier k U,
          q.2 ∈ RepresentationSemiring.badPart g (RepresentationSemiring.closure L.labels) ∧
            x = labelSum L.labels q.1 + q.2 := by
  rw [HasGoodBadDecomposition, RepresentationSemiring.sInter_add_closed_eq_range, labelSum_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact ⟨h1, (RepresentationSemiring.existsUnique_pair_iff_existsUnique_multiplicities L.labels
      L.isSimpleModule L.eq_of_iso _ _).1 h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1]
    exact (RepresentationSemiring.existsUnique_pair_iff_existsUnique_multiplicities L.labels
      L.isSimpleModule L.eq_of_iso _ _).2 h2

/-- In the setting of the source, a ribbon structure with its pivotal element `g = u v⁻¹` and a
label set `L` that satisfy the axiom: every `x` in `R(L)` has well defined multiplicities
`N a` of the labels and a well defined bad part. -/
theorem existsUnique_multiplicities_of_ribbonStructure (R : RibbonStructure k U)
    (L : ModularLabels k U) (h : HasGoodBadDecomposition R.pivotal L.labels)
    (x : Hopf.RepSemiring.Carrier k U)
    (hx : x ∈ RepresentationSemiring.closure L.labels) :
    ∃! q : (L.labels → ℕ) × Hopf.RepSemiring.Carrier k U,
      q.2 ∈ RepresentationSemiring.badPart R.pivotal (RepresentationSemiring.closure L.labels) ∧
        x = labelSum L.labels q.1 + q.2 :=
  ((hasGoodBadDecomposition_iff_multiplicities_of_modularLabels R.pivotal L).1 h).2 x hx

/-- `R(L)` contains the classes of the labels and the trivial representation, and it is closed
under tensor products and direct sums. -/
theorem mem_closure (L : Finset (FDRep k U)) :
    (∀ a ∈ L, (FDRep.classOf a) ∈ RepresentationSemiring.closure L) ∧
      (1 : Hopf.RepSemiring.Carrier k U) ∈ RepresentationSemiring.closure L ∧
      (∀ x ∈ RepresentationSemiring.closure L, ∀ y ∈ RepresentationSemiring.closure L,
        x * y ∈ RepresentationSemiring.closure L) ∧
      ∀ x ∈ RepresentationSemiring.closure L, ∀ y ∈ RepresentationSemiring.closure L,
        x + y ∈ RepresentationSemiring.closure L :=
  ⟨fun a ha => Set.mem_sInter.2 fun _ hS => hS.2.2.1 a ha,
    Set.mem_sInter.2 fun _ hS => hS.2.1,
    fun x hx y hy => Set.mem_sInter.2 fun S hS =>
      hS.2.2.2.2 x (Set.mem_sInter.1 hx S hS) y (Set.mem_sInter.1 hy S hS),
    fun x hx y hy => Set.mem_sInter.2 fun S hS =>
      hS.2.2.2.1 x (Set.mem_sInter.1 hx S hS) y (Set.mem_sInter.1 hy S hS)⟩

/-- The fusion rule, which the axiom is for: in a ribbon structure with a label set `L` that
satisfy the axiom, the tensor product `a ⊗ b` of two labels is `(⊕_{c ∈ L} N c · c) ⊕ x_B` for
uniquely determined multiplicities `N c` and a uniquely determined bad `x_B`.  The tensor product
lies in `R(L)` because `R(L)` is closed under tensor products. -/
theorem existsUnique_fusion_multiplicities (R : RibbonStructure k U) (L : ModularLabels k U)
    (h : HasGoodBadDecomposition R.pivotal L.labels) (a b : L.labels) :
    ∃! q : (L.labels → ℕ) × Hopf.RepSemiring.Carrier k U,
      q.2 ∈ RepresentationSemiring.badPart R.pivotal (RepresentationSemiring.closure L.labels) ∧
        (FDRep.classOf (a.1.tensor b.1)) =
          labelSum L.labels q.1 + q.2 :=
  existsUnique_multiplicities_of_ribbonStructure R L h _
    ((mem_closure L.labels).2.2.1 _ ((mem_closure L.labels).1 a.1 a.2) _
      ((mem_closure L.labels).1 b.1 b.2))

/-- The multiplicities of the labels in a direct sum of labels are those of the sum: distinct
labels are independent in `R(L)`. -/
theorem labelSum_injective_of_modularLabels (L : ModularLabels k U) :
    Function.Injective (labelSum L.labels) := by
  rw [labelSum_eq]
  exact RepresentationSemiring.labelSum_injective L.labels L.isSimpleModule L.eq_of_iso

end Multiplicities

/-! ### The modular Hopf algebra setting: ribbon structures and label sets of `ℚ[ℤ/2]` -/

/-- Example in the setting of the source. `ℚ[ℤ/2]` with the ribbon structure `R = 1 ⊗ 1`,
`v = 1`, whose pivotal element is `u v⁻¹ = 1`, and the label set `{1, sgn}` satisfy the axiom. -/
theorem hasGoodBadDecomposition_trivialRibbon_signModularLabels :
    HasGoodBadDecomposition trivialRibbon.pivotal DualityIsosSanity.signModularLabels.labels :=
  GoodBadSignExample.hasGoodBadDecomposition_signLabels

/-- At the pivotal element `σ` a character `χ` of `ℚ[ℤ/2]` with `χ σ ≠ 0` is good: its
quantum dimension is `χ σ`. -/
theorem isGood_charRep_pivotalSigma (χ : SignAlgebra →ₐ[ℚ] ℚ) (hχ : χ sigma ≠ 0) :
    (charRep χ ℚ).IsGood pivotalSigma :=
  ⟨isSimpleModule_charRep χ, by
    rw [quantumDimension_pivotalSigma, trace_charRep, finrank_charRep_self, Nat.cast_one, mul_one]
    exact hχ⟩

/-- At the pivotal element `σ` the zero representation is bad. -/
theorem zero_mem_badPart_pivotalSigma {R : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra)}
    (h0 : 0 ∈ R) : 0 ∈ RepresentationSemiring.badPart pivotalSigma R := by
  refine ⟨h0, fun X hX f => ?_⟩
  obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).1 hX
  have : Subsingleton (FDRep.trivial (k := ℚ) (U := SignAlgebra) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton X := (linearEquivOfIso e).toEquiv.subsingleton
  have hf : X.ρ pivotalSigma.val ∘ₗ f.toLinearMap = 0 :=
    LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [FDRep.quantumTrace, hf, map_zero]

/-- At the pivotal element `σ` only the zero representation of `ℚ[ℤ/2]` is bad: the
quantum trace of the endomorphism `σ` of `X` is `tr (σ σ) = dim X`. -/
theorem eq_zero_of_mem_badPart_pivotalSigma {R : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra)}
    {y : Hopf.RepSemiring.Carrier ℚ SignAlgebra}
    (hy : y ∈ RepresentationSemiring.badPart pivotalSigma R) : y = 0 := by
  obtain ⟨X, rfl⟩ := FDRep.exists_classOf_eq y
  have h : LinearMap.trace ℚ X (X.ρ sigma ∘ₗ X.ρ sigma) = 0 :=
    hy.2 X rfl ⟨X.ρ sigma, fun a => by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_comm]⟩
  rw [← Module.End.mul_eq_comp, ← map_mul, sigma_mul_sigma, map_one, LinearMap.trace_one] at h
  have hd : Module.finrank ℚ X = 0 := by exact_mod_cast h
  have : Subsingleton X := Module.finrank_zero_iff.1 hd
  have : Subsingleton (FDRep.trivial (k := ℚ) (U := SignAlgebra) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  exact (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).2
    ⟨isoOfSubsingleton _ _⟩

/-- Example in the setting of the source, with a pivotal element other than `1`. `ℚ[ℤ/2]` with
the ribbon structure `R = 1 ⊗ 1`, `v = σ`, whose pivotal element is `u v⁻¹ = σ`, and the label
set `{1, sgn}` satisfy the axiom: the labels have the quantum dimensions `1` and `-1`, so both
are good, every representation is a sum of copies of them, and only `0` is bad. -/
theorem hasGoodBadDecomposition_sigmaRibbon_signModularLabels :
    HasGoodBadDecomposition sigmaRibbon.pivotal DualityIsosSanity.signModularLabels.labels := by
  classical
  show HasGoodBadDecomposition pivotalSigma signLabels
  have hmemL (a : FDRep ℚ SignAlgebra) (ha : a ∈ signLabels) :
      (FDRep.classOf a) ∈
        RepresentationSemiring.closure signLabels :=
    Set.mem_sInter.2 fun _ hS => hS.2.2.1 a ha
  have h1L : FDRep.trivial ℚ ∈ signLabels := Finset.mem_insert_self _ _
  have hsL : sgnRep ∈ signLabels := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h0G : (0 : Hopf.RepSemiring.Carrier ℚ SignAlgebra) ∈
      (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalSigma (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))) :=
    by rw [RepresentationSemiring.insert_zero_goodSubsemigroup]; exact Set.mem_sInter.2 fun _ hS => hS.1
  have haddG : ∀ x ∈ (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalSigma
      (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))), ∀ y ∈ (insert 0 (RepresentationSemiring.goodSubsemigroup
        pivotalSigma (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))), x + y ∈
          (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalSigma
            (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))) :=
    by
      rw [RepresentationSemiring.insert_zero_goodSubsemigroup]
      exact fun x hx y hy => Set.mem_sInter.2 fun S hS =>
          hS.2.2 x (Set.mem_sInter.1 hx S hS) y (Set.mem_sInter.1 hy S hS)
  have h1G : (FDRep.classOf (charRep (Bialgebra.counitAlgHom ℚ SignAlgebra) ℚ)) ∈
        (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalSigma (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))) :=
    by rw [RepresentationSemiring.insert_zero_goodSubsemigroup]; exact
      Set.mem_sInter.2 fun _ hS => hS.2.1 _ (isGood_charRep_pivotalSigma _ (by
        rw [counit_sigma]; exact one_ne_zero)) (hmemL _ h1L)
  have hsG : (FDRep.classOf (charRep sign ℚ)) ∈
      (insert 0 (RepresentationSemiring.goodSubsemigroup pivotalSigma (RepresentationSemiring.closure signLabels) : Set (Hopf.RepSemiring.Carrier ℚ SignAlgebra))) :=
    by rw [RepresentationSemiring.insert_zero_goodSubsemigroup]; exact
      Set.mem_sInter.2 fun _ hS => hS.2.1 _ (isGood_charRep_pivotalSigma _ (by
        rw [sign_sigma]; norm_num)) (hmemL _ hsL)
  have h0R : (0 : Hopf.RepSemiring.Carrier ℚ SignAlgebra) ∈
      RepresentationSemiring.closure signLabels := Set.mem_sInter.2 fun _ hS => hS.1
  have hins := RepresentationSemiring.insert_zero_goodSubsemigroup pivotalSigma
    (RepresentationSemiring.closure signLabels)
  rw [hins] at h1G hsG h0G haddG
  rw [HasGoodBadDecomposition, hins]
  refine ⟨Set.Subset.antisymm (fun y hy => Set.mem_sInter.2 fun S hS =>
      Set.mem_sInter.1 hy S ⟨hS.1, fun Z hZ _ => ?_, hS.2.2⟩)
    (fun y hy => Set.mem_sInter.1 hy _ ⟨h0G, fun a ha => ?_, haddG⟩),
    fun x _ => ⟨(x, 0), ⟨?_, zero_mem_badPart_pivotalSigma h0R, (add_zero' x).symm⟩, ?_⟩⟩
  · rcases toSkeleton_eq_of_isSimple hZ.1 with h | h
    · rw [h]; exact hS.2.1 _ h1L
    · rw [h]; exact hS.2.1 _ hsL
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact h1G
    · rw [Finset.mem_singleton.1 ha]; exact hsG
  · obtain ⟨X, rfl⟩ := FDRep.exists_classOf_eq x
    show (FDRep.classOf X) ∈ _
    rw [toSkeleton_eq_add X]
    exact haddG _ (toSkeleton_charRep_mem _ h0G h1G haddG _) _
      (toSkeleton_charRep_mem _ h0G hsG haddG _)
  · rintro ⟨p₁, p₂⟩ ⟨-, hp₂, hxp⟩
    obtain rfl := eq_zero_of_mem_badPart_pivotalSigma hp₂
    rw [add_zero'] at hxp
    rw [hxp]

/-- Value. The direct sum of one copy of each of the labels `1` and `sgn` of `ℚ[ℤ/2]` is the
class of the regular representation `1 ⊕ sgn`. -/
theorem labelSum_signModularLabels_one_eq_regRep :
    labelSum DualityIsosSanity.signModularLabels.labels (fun _ => 1) =
      FDRep.classOf regRep := by
  classical
  rw [labelSum_eq]
  show ∑ a : signLabels, 1 • FDRep.classOf a.1 = _
  rw [Finset.sum_coe_sort signLabels fun a => 1 • FDRep.classOf a, signLabels,
    Finset.sum_pair trivial_ne_sgnRep', one_smul, one_smul]
  rfl

/-- Value. The multiplicities of the regular representation `1 ⊕ sgn` of `ℚ[ℤ/2]`: each of the
labels `1` and `sgn` occurs once and the bad part is zero, for the pivotal element `σ`. -/
theorem multiplicities_regRep_sigmaRibbon
    (q : (DualityIsosSanity.signModularLabels.labels → ℕ) × Hopf.RepSemiring.Carrier ℚ SignAlgebra)
    (hq : q.2 ∈ RepresentationSemiring.badPart sigmaRibbon.pivotal
      (RepresentationSemiring.closure DualityIsosSanity.signModularLabels.labels))
    (h : FDRep.classOf regRep =
      labelSum DualityIsosSanity.signModularLabels.labels q.1 + q.2) :
    (∀ a, q.1 a = 1) ∧ q.2 = 0 := by
  have h2 : q.2 = 0 := eq_zero_of_mem_badPart_pivotalSigma hq
  rw [h2, add_zero', ← labelSum_signModularLabels_one_eq_regRep] at h
  exact ⟨fun a => (congrFun (labelSum_injective_of_modularLabels
    DualityIsosSanity.signModularLabels h) a).symm, h2⟩

/-- Value. The tensor square of the sign representation of `ℚ[ℤ/2]` is the trivial
representation: `sgn ⊗ sgn = 1` in `R(ℚ[ℤ/2])`. -/
theorem toSkeleton_sgnRep_tensor_self :
    (FDRep.classOf (sgnRep.tensor sgnRep)) =
      FDRep.classOf (FDRep.trivial ℚ) := by
  have hneg (x : sgnRep) : sgnRep.ρ sigma x = -x :=
    (charRep_ρ_apply sign ℚ sigma x).trans (by rw [sign_sigma]; exact neg_one_smul ℚ _)
  have hmap : TensorProduct.map (sgnRep.ρ sigma) (sgnRep.ρ sigma) = LinearMap.id :=
    TensorProduct.ext' fun x y => by
      rw [TensorProduct.map_tmul, hneg x, hneg y, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
        neg_neg, LinearMap.id_apply]
  have hσ (w : sgnRep.tensor sgnRep) : (sgnRep.tensor sgnRep).ρ sigma w =
      Bialgebra.counitAlgHom ℚ SignAlgebra sigma • w := by
    rw [tensor_ρ_sigma, hmap, counit_sigma, one_smul]
    rfl
  exact (FDRep.classOf_eq_classOf_iff (X := sgnRep.tensor sgnRep)
    (Y := charRep (Bialgebra.counitAlgHom ℚ SignAlgebra) ℚ)).2
    ⟨isoOfLinearEquiv (Y := charRep (Bialgebra.counitAlgHom ℚ SignAlgebra) (sgnRep.tensor sgnRep))
        (LinearEquiv.refl ℚ _) (fun a => LinearMap.ext fun w => by
          show (sgnRep.tensor sgnRep).ρ a w = (charRep _ (sgnRep.tensor sgnRep)).ρ a w
          rw [ρ_apply_of_ρ_sigma _ (hσ w) a]
          rfl) ≪≫
      charRepIso _ (TensorProduct.lid ℚ ℚ)⟩

open Classical in
/-- Value of the fusion rule. For `ℚ[ℤ/2]` with the labels `1`, `sgn` and the pivotal element
`σ`: in `sgn ⊗ sgn` the label `1` occurs once, the label `sgn` does not occur, and the bad part
is zero. -/
theorem fusion_multiplicities_sgnRep_sigmaRibbon
    (q : (DualityIsosSanity.signModularLabels.labels → ℕ) × Hopf.RepSemiring.Carrier ℚ SignAlgebra)
    (hq : q.2 ∈ RepresentationSemiring.badPart sigmaRibbon.pivotal
      (RepresentationSemiring.closure DualityIsosSanity.signModularLabels.labels))
    (h : FDRep.classOf (sgnRep.tensor sgnRep) =
      labelSum DualityIsosSanity.signModularLabels.labels q.1 + q.2) :
    q.1 = Pi.single ⟨FDRep.trivial ℚ, DualityIsosSanity.signModularLabels.trivial_mem⟩ 1 ∧
      q.2 = 0 := by
  have h2 : q.2 = 0 := eq_zero_of_mem_badPart_pivotalSigma hq
  rw [h2, add_zero', toSkeleton_sgnRep_tensor_self,
    ← (labelSum_zero_single DualityIsosSanity.signModularLabels.labels
      ⟨FDRep.trivial ℚ, DualityIsosSanity.signModularLabels.trivial_mem⟩).2] at h
  exact ⟨(labelSum_injective_of_modularLabels DualityIsosSanity.signModularLabels h).symm, h2⟩

/-- The set `{1, 1 ⊕ 1}` of representations of `ℚ[ℤ/2]`.  It is not a label set: `1 ⊕ 1`
is not irreducible. -/
noncomputable def doubledLabels : Finset (FDRep ℚ SignAlgebra) :=
  open Classical in {FDRep.trivial ℚ, (FDRep.trivial ℚ).prod (FDRep.trivial ℚ)}

/-- Fails outside the setting of the source. For the set `{1, 1 ⊕ 1}` the multiplicities are not
determined by the class: two copies of `1` and one copy of `1 ⊕ 1` are isomorphic. -/
theorem not_injective_labelSum_doubledLabels :
    ¬ Function.Injective (labelSum doubledLabels) := by
  classical
  intro hinj
  rw [labelSum_eq] at hinj
  have hne : FDRep.trivial (k := ℚ) (U := SignAlgebra) ℚ ≠
      (FDRep.trivial ℚ).prod (FDRep.trivial ℚ) := fun h => by
    have h' : Module.finrank ℚ ℚ = Module.finrank ℚ (ℚ × ℚ) :=
      congrArg (fun X : FDRep ℚ SignAlgebra => Module.finrank ℚ X) h
    rw [Module.finrank_prod, Module.finrank_self] at h'
    norm_num at h'
  have ha : FDRep.trivial (k := ℚ) (U := SignAlgebra) ℚ ∈ doubledLabels :=
    Finset.mem_insert_self _ _
  have hb : (FDRep.trivial (k := ℚ) (U := SignAlgebra) ℚ).prod (FDRep.trivial ℚ) ∈
      doubledLabels := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h1 : RepresentationSemiring.labelSum doubledLabels
      (Pi.single ⟨_, ha⟩ 1 + Pi.single ⟨_, ha⟩ 1) =
        RepresentationSemiring.labelSum doubledLabels (Pi.single ⟨_, hb⟩ 1) := by
    rw [RepresentationSemiring.labelSum_add, RepresentationSemiring.labelSum_single,
      RepresentationSemiring.labelSum_single]
    rfl
  have h2 := congrFun (hinj h1) ⟨_, ha⟩
  rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (fun h => hne (congrArg Subtype.val h))]
    at h2
  norm_num at h2

section Fusion

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- Under the axiom a label set is closed under fusion into good irreducibles: if the tensor
product `a ⊗ b` of two labels is irreducible with non-zero quantum dimension, it is isomorphic to
a label.  The class of `a ⊗ b` lies in `R(L)` because `R(L)` is closed under tensor products; it
is good, so by the first clause it is a direct sum of labels, and an irreducible that is
isomorphic to no label receives no non-zero morphism from itself through such a sum (Schur). -/
theorem exists_iso_label_of_isGood_tensor (g : PivotalElement k U) (L : ModularLabels k U)
    (h : HasGoodBadDecomposition g L.labels) (a b : L.labels)
    (hab : (a.1.tensor b.1).IsGood g) : ∃ c ∈ L.labels, Nonempty (a.1.tensor b.1 ≅ c) := by
  by_contra hc
  obtain ⟨S, h0, hL, hadd, hZ⟩ := RepresentationSemiring.exists_add_closed_not_mem L.labels
    L.isSimpleModule hab.1 fun c hcL e => hc ⟨c, hcL, e⟩
  have hgood : (FDRep.classOf (a.1.tensor b.1)) ∈
      (insert 0 (RepresentationSemiring.goodSubsemigroup g (RepresentationSemiring.closure L.labels) : Set _)) :=
    by rw [RepresentationSemiring.insert_zero_goodSubsemigroup]; exact
      Set.mem_sInter.2 fun _ hS => hS.2.1 _ hab ((mem_closure L.labels).2.2.1 _
        ((mem_closure L.labels).1 a.1 a.2) _ ((mem_closure L.labels).1 b.1 b.2))
  rw [h.1] at hgood
  exact hZ (Set.mem_sInter.1 hgood S ⟨h0, hL, hadd⟩)

end Fusion

/-- The set `{1, χ}` of representations of `ℂ[ℤ/4]`, `χ` the character with `χ g = i`, is a label
set: its two members are irreducible and not isomorphic, `1` is one of them, and the identity is
an involution fixing `1`. -/
theorem exists_modularLabels_chiLabels :
    ∃ L : ModularLabels ℂ CyclicFour.C4, L.labels = CyclicFour.chiLabels :=
  ⟨{ labels := CyclicFour.chiLabels
     isSimpleModule := fun _ ha => (CyclicFour.isGood_of_mem_chiLabels ha).1
     eq_of_iso := fun a ha b hb e => by
       rcases CyclicFour.mem_chiLabels.1 ha with rfl | rfl <;>
         rcases CyclicFour.mem_chiLabels.1 hb with rfl | rfl
       · rfl
       · exact absurd e CyclicFour.not_nonempty_trivial_iso_chiRep
       · exact absurd (e.map Iso.symm) CyclicFour.not_nonempty_trivial_iso_chiRep
       · rfl
     trivial_mem := CyclicFour.trivial_mem_chiLabels
     hat := id
     hat_involutive := fun _ => rfl
     hat_trivial := rfl }, rfl⟩

/-- Fails. For `ℂ[ℤ/4]` with the label set `{1, χ}` the axiom fails at the pivotal element `1`,
although both labels are good: `χ ⊗ χ`, on which `g` acts by `-1`, lies in `R(L)` and is good,
but it is not a direct sum of copies of `1` and `χ`.  A label set that satisfies the axiom is
closed under fusion. -/
theorem not_hasGoodBadDecomposition_chiLabels :
    (∀ a ∈ CyclicFour.chiLabels, a.IsGood CyclicFour.pivotalOne) ∧
      ¬ HasGoodBadDecomposition CyclicFour.pivotalOne CyclicFour.chiLabels := by
  refine ⟨fun _ ha => CyclicFour.isGood_of_mem_chiLabels ha, fun h => ?_⟩
  obtain ⟨S, h0, hL, hadd, hZ⟩ := CyclicFour.exists_add_closed_not_mem_chiLabels
  have hgood : (FDRep.classOf (CyclicFour.chiRep.tensor CyclicFour.chiRep)) ∈ (insert 0 (RepresentationSemiring.goodSubsemigroup
        CyclicFour.pivotalOne (RepresentationSemiring.closure CyclicFour.chiLabels) : Set _)) :=
    by rw [RepresentationSemiring.insert_zero_goodSubsemigroup]; exact
      Set.mem_sInter.2 fun _ hS => hS.2.1 _ CyclicFour.isGood_tensor_chiRep
        ((mem_closure CyclicFour.chiLabels).2.2.1 _
          ((mem_closure CyclicFour.chiLabels).1 _ CyclicFour.chiRep_mem_chiLabels) _
          ((mem_closure CyclicFour.chiLabels).1 _ CyclicFour.chiRep_mem_chiLabels))
  rw [h.1] at hgood
  exact hZ (Set.mem_sInter.1 hgood S ⟨h0, hL, hadd⟩)

end HopfAlgebra.GoodBadSanity

namespace HopfAlgebra.RibbonStructureSanity

open GoodBadSignExample GlobalDimensionSignExample Coalgebra
open scoped TensorProduct

section General

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- Property. The first leg of the `R`-matrix turns the product of characters into the product of
`U`: for algebra maps `χ, ψ : U → k`, with product `χ ψ = (χ ⊗ ψ) ∘ Δ`, one has
`((χ ψ) ⊗ id) R = (χ ⊗ id) R · (ψ ⊗ id) R`. -/
theorem map_comul_rMatrix (S : RibbonStructure k U) (χ ψ : U →ₐ[k] k) :
    Algebra.TensorProduct.map ((Algebra.TensorProduct.lift χ ψ fun _ _ => Commute.all _ _).comp
      (Bialgebra.comulAlgHom k U)) (AlgHom.id k U) S.rMatrix =
    Algebra.TensorProduct.map χ (AlgHom.id k U) S.rMatrix *
      Algebra.TensorProduct.map ψ (AlgHom.id k U) S.rMatrix :=
  RMatrix.map_lift_comul S.comul_map_left χ ψ

/-- Property. The second leg of the `R`-matrix turns the product of characters into the opposite
product of `U`: `(id ⊗ (χ ψ)) R = (id ⊗ ψ) R · (id ⊗ χ) R`. -/
theorem map_comul_rMatrix_right (S : RibbonStructure k U) (χ ψ : U →ₐ[k] k) :
    Algebra.TensorProduct.map (AlgHom.id k U)
      ((Algebra.TensorProduct.lift χ ψ fun _ _ => Commute.all _ _).comp
        (Bialgebra.comulAlgHom k U)) S.rMatrix =
    Algebra.TensorProduct.map (AlgHom.id k U) ψ S.rMatrix *
      Algebra.TensorProduct.map (AlgHom.id k U) χ S.rMatrix :=
  RMatrix.map_lift_comul_right S.comul_map_right χ ψ

/-- Property. `(ε ⊗ id) R = 1`. -/
theorem rTensor_counit_rMatrix (S : RibbonStructure k U) :
    TensorProduct.lid k U ((counit (R := k) (A := U)).rTensor U S.rMatrix) = 1 := by
  have h := RMatrix.counitLeftHom_eq_one S.comul_map_left S.ribbon S.comul_ribbon
  have h' : ∀ t : U ⊗[k] U, TensorProduct.lid k U ((counit (R := k) (A := U)).rTensor U t) =
      RMatrix.counitLeftHom k U t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul a b =>
      rw [RMatrix.counitLeftHom_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        Algebra.smul_def]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  rw [h', h]

/-- Property. The inverse of the `R`-matrix is `(S ⊗ id) R`: `(S ⊗ id) R · R = 1`. -/
theorem map_antipode_rMatrix_mul (S : RibbonStructure k U) :
    TensorProduct.map (antipode k) LinearMap.id S.rMatrix * S.rMatrix = 1 := by
  have h := RMatrix.mapAntipode_mul S.comul_map_left
  rw [RMatrix.counitLeftHom_eq_one S.comul_map_left S.ribbon S.comul_ribbon,
    ← Algebra.TensorProduct.one_def] at h
  exact h

/-- Property. The inverse of the `R`-matrix is `(S ⊗ id) R`: `R · (S ⊗ id) R = 1`. -/
theorem rMatrix_mul_map_antipode (S : RibbonStructure k U) :
    S.rMatrix * TensorProduct.map (antipode k) LinearMap.id S.rMatrix = 1 := by
  have h := RMatrix.mul_mapAntipode S.comul_map_left
  rw [RMatrix.counitLeftHom_eq_one S.comul_map_left S.ribbon S.comul_ribbon,
    ← Algebra.TensorProduct.one_def] at h
  exact h

/-- Property. The Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` in `U ⊗ U ⊗ U`, with
`R₁₂ = R ⊗ 1`, `R₁₃ = Σ r ⊗ 1 ⊗ r'` and `R₂₃ = Σ 1 ⊗ r ⊗ r'`. -/
theorem yangBaxter_rMatrix (S : RibbonStructure k U) :
    S.rMatrix ⊗ₜ[k] (1 : U) *
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
            (AlgHom.id k U) S.rMatrix *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
            (AlgHom.id k U) S.rMatrix) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
          (AlgHom.id k U) S.rMatrix *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
          (AlgHom.id k U) S.rMatrix *
        S.rMatrix ⊗ₜ[k] (1 : U) := by
  have step : ∀ t : U ⊗[k] U,
      Algebra.TensorProduct.map
          (((Algebra.TensorProduct.comm k U U : U ⊗[k] U ≃ₐ[k] U ⊗[k] U) :
            U ⊗[k] U →ₐ[k] U ⊗[k] U).comp (Bialgebra.comulAlgHom k U)) (AlgHom.id k U) t *
          S.rMatrix ⊗ₜ[k] (1 : U) =
        S.rMatrix ⊗ₜ[k] (1 : U) *
          Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, zero_mul, mul_zero]
    | tmul x z =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, AlgHom.id_apply, mul_one, one_mul]
      exact congrArg (· ⊗ₜ[k] z) (S.comul_comm x)
    | add a b ha hb => rw [map_add, map_add, add_mul, mul_add, ha, hb]
  have hL : ((Algebra.TensorProduct.comm k U U : U ⊗[k] U ≃ₐ[k] U ⊗[k] U) :
      U ⊗[k] U →ₐ[k] U ⊗[k] U).comp Algebra.TensorProduct.includeLeft =
        Algebra.TensorProduct.includeRight :=
    AlgHom.ext fun x => Algebra.TensorProduct.comm_tmul k x 1
  have hR : ((Algebra.TensorProduct.comm k U U : U ⊗[k] U ≃ₐ[k] U ⊗[k] U) :
      U ⊗[k] U →ₐ[k] U ⊗[k] U).comp Algebra.TensorProduct.includeRight =
        Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun x => Algebra.TensorProduct.comm_tmul k 1 x
  have h := step S.rMatrix
  rw [← AlgHom.comp_id (AlgHom.id k U), Algebra.TensorProduct.map_comp, AlgHom.comp_apply,
    S.comul_map_left, map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, hL, hR,
    AlgHom.comp_id] at h
  rw [S.comul_map_left] at h
  exact h.symm

/-- Property. The square of the ribbon element is `u S(u)`, for the Drinfeld element
`u = Σ S(r') r`: indeed `u = g v` with `v` central, `S(v) = v` and `g S(g) = 1`. -/
theorem ribbon_mul_ribbon (S : RibbonStructure k U) :
    (S.ribbon : U) * S.ribbon =
      LinearMap.mul' k U (TensorProduct.map (antipode k) LinearMap.id
          (Algebra.TensorProduct.comm k U U S.rMatrix)) *
        antipode k (LinearMap.mul' k U (TensorProduct.map (antipode k) LinearMap.id
          (Algebra.TensorProduct.comm k U U S.rMatrix))) := by
  have hg := S.pivotal.isGroupLikeElem.mul_antipode_cancel
  have hc := S.ribbon_mul_comm S.pivotal.val
  rw [← S.pivotal_mul_ribbon, antipode_mul_antidistrib, S.antipode_ribbon, ← hc, mul_assoc,
    ← mul_assoc S.pivotal.val, ← hc, mul_assoc, hg, mul_one]

/-- Property. The counit of the ribbon element is `1`: `ε(g) = 1`, and the counit of the Drinfeld
element `u = g v` is `(ε ⊗ ε) R = 1`. -/
theorem counit_ribbon (S : RibbonStructure k U) : counit (R := k) (S.ribbon : U) = 1 := by
  have hu : ∀ t : U ⊗[k] U, counit (R := k) (LinearMap.mul' k U (TensorProduct.map (antipode k)
      LinearMap.id (Algebra.TensorProduct.comm k U U t))) =
        counit (R := k) (RMatrix.counitLeftHom k U t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.id_apply, Bialgebra.counit_mul, counit_antipode, RMatrix.counitLeftHom_tmul,
        Bialgebra.counit_mul, Bialgebra.counit_algebraMap, mul_comm]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]
  have h := congrArg (counit (R := k)) S.pivotal_mul_ribbon
  rw [Bialgebra.counit_mul, S.pivotal.isGroupLikeElem.counit_eq_one, one_mul, hu,
    RMatrix.counitLeftHom_eq_one S.comul_map_left S.ribbon S.comul_ribbon,
    Bialgebra.counit_one] at h
  exact h

end General

section Sign

/-- The element `½ (1 ⊗ 1 + σ ⊗ 1 + 1 ⊗ σ - σ ⊗ σ)` of `ℚ[ℤ/2] ⊗ ℚ[ℤ/2]`: in the basis of
the two characters `1`, `sgn` of `ℤ/2` it is the bicharacter with the value `-1` on the pair
`(sgn, sgn)` and `1` on the other three pairs. -/
noncomputable def signRMatrix : SignAlgebra ⊗[ℚ] SignAlgebra :=
  (2⁻¹ : ℚ) • ((1 : SignAlgebra) ⊗ₜ[ℚ] (1 : SignAlgebra) + sigma ⊗ₜ[ℚ] (1 : SignAlgebra) +
    (1 : SignAlgebra) ⊗ₜ[ℚ] sigma - sigma ⊗ₜ[ℚ] sigma)

/-- Twice one half is one, in any algebra over `ℚ`. -/
theorem two_mul_half (A : Type) [Ring A] [Algebra ℚ A] : (2 : A) * algebraMap ℚ A 2⁻¹ = 1 := by
  rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
  norm_num

/-- The element as a polynomial in the commuting involutions `σ ⊗ 1` and `1 ⊗ σ`. -/
theorem signRMatrix_eq : signRMatrix = algebraMap ℚ _ 2⁻¹ *
    (1 + sigma ⊗ₜ[ℚ] (1 : SignAlgebra) + (1 : SignAlgebra) ⊗ₜ[ℚ] sigma -
      sigma ⊗ₜ[ℚ] (1 : SignAlgebra) * (1 : SignAlgebra) ⊗ₜ[ℚ] sigma) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact Algebra.smul_def (2⁻¹ : ℚ) ((1 : SignAlgebra) ⊗ₜ[ℚ] (1 : SignAlgebra) +
    sigma ⊗ₜ[ℚ] (1 : SignAlgebra) + (1 : SignAlgebra) ⊗ₜ[ℚ] sigma - sigma ⊗ₜ[ℚ] sigma)

/-- `σ` is grouplike. -/
theorem comul_sigma : comul (R := ℚ) sigma = sigma ⊗ₜ[ℚ] sigma :=
  (MonoidAlgebra.isGroupLikeElem_of (R := ℚ) (-1 : ℤˣ)).comul_eq_tmul_self

/-- `ℚ[ℤ/2]` is cocommutative. -/
theorem comm_comul (x : SignAlgebra) :
    Algebra.TensorProduct.comm ℚ SignAlgebra SignAlgebra (comul x) = comul x := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    rw [(MonoidAlgebra.isGroupLikeElem_of (R := ℚ) m).comul_eq_tmul_self,
      Algebra.TensorProduct.comm_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

/-- `σ ⊗ 1` is an involution. -/
theorem sigma_tmul_one_mul_self : (sigma ⊗ₜ[ℚ] (1 : SignAlgebra)) *
    (sigma ⊗ₜ[ℚ] (1 : SignAlgebra)) = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one,
    Algebra.TensorProduct.one_def]

/-- `1 ⊗ σ` is an involution. -/
theorem one_tmul_sigma_mul_self : ((1 : SignAlgebra) ⊗ₜ[ℚ] sigma) *
    ((1 : SignAlgebra) ⊗ₜ[ℚ] sigma) = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one,
    Algebra.TensorProduct.one_def]

/-- The element is its own inverse. -/
theorem signRMatrix_mul_self : signRMatrix * signRMatrix = 1 := by
  have ha := sigma_tmul_one_mul_self
  have hb := one_tmul_sigma_mul_self
  have hc := two_mul_half (SignAlgebra ⊗[ℚ] SignAlgebra)
  rw [signRMatrix_eq]
  grind

/-- The element is symmetric. -/
theorem comm_signRMatrix :
    Algebra.TensorProduct.comm ℚ SignAlgebra SignAlgebra signRMatrix = signRMatrix := by
  rw [signRMatrix, map_smul, map_sub, map_add, map_add, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.comm_tmul, add_right_comm]

/-- `(Δ ⊗ id) R = R₁₃ R₂₃` for the element. -/
theorem map_comul_signRMatrix :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ SignAlgebra) (AlgHom.id ℚ SignAlgebra)
        signRMatrix =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : SignAlgebra →ₐ[ℚ] SignAlgebra ⊗[ℚ] SignAlgebra)
          (AlgHom.id ℚ SignAlgebra) signRMatrix *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : SignAlgebra →ₐ[ℚ] SignAlgebra ⊗[ℚ] SignAlgebra)
          (AlgHom.id ℚ SignAlgebra) signRMatrix := by
  have hx : ((sigma ⊗ₜ[ℚ] (1 : SignAlgebra)) ⊗ₜ[ℚ] (1 : SignAlgebra)) *
      ((sigma ⊗ₜ[ℚ] (1 : SignAlgebra)) ⊗ₜ[ℚ] (1 : SignAlgebra)) = 1 := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one,
      Algebra.TensorProduct.one_def]
  have hy : (((1 : SignAlgebra) ⊗ₜ[ℚ] sigma) ⊗ₜ[ℚ] (1 : SignAlgebra)) *
      (((1 : SignAlgebra) ⊗ₜ[ℚ] sigma) ⊗ₜ[ℚ] (1 : SignAlgebra)) = 1 := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one,
      Algebra.TensorProduct.one_def]
  have hz : ((1 : SignAlgebra ⊗[ℚ] SignAlgebra) ⊗ₜ[ℚ] sigma) *
      ((1 : SignAlgebra ⊗[ℚ] SignAlgebra) ⊗ₜ[ℚ] sigma) = 1 := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one,
      Algebra.TensorProduct.one_def]
  have hxy : ((sigma ⊗ₜ[ℚ] sigma) ⊗ₜ[ℚ] (1 : SignAlgebra)) =
      ((sigma ⊗ₜ[ℚ] (1 : SignAlgebra)) ⊗ₜ[ℚ] (1 : SignAlgebra)) *
        (((1 : SignAlgebra) ⊗ₜ[ℚ] sigma) ⊗ₜ[ℚ] (1 : SignAlgebra)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hc := two_mul_half ((SignAlgebra ⊗[ℚ] SignAlgebra) ⊗[ℚ] SignAlgebra)
  simp only [signRMatrix_eq, map_mul, map_add, map_sub, map_one, AlgHom.commutes,
    Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, comul_sigma,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.coe_id, id_eq, hxy]
  grind

/-- `(id ⊗ Δ) R = R₁₃ R₁₂` for the element. -/
theorem map_id_comul_signRMatrix :
    Algebra.TensorProduct.map (AlgHom.id ℚ SignAlgebra) (Bialgebra.comulAlgHom ℚ SignAlgebra)
        signRMatrix =
      Algebra.TensorProduct.map (AlgHom.id ℚ SignAlgebra)
          (Algebra.TensorProduct.includeRight : SignAlgebra →ₐ[ℚ] SignAlgebra ⊗[ℚ] SignAlgebra)
          signRMatrix *
        Algebra.TensorProduct.map (AlgHom.id ℚ SignAlgebra)
          (Algebra.TensorProduct.includeLeft : SignAlgebra →ₐ[ℚ] SignAlgebra ⊗[ℚ] SignAlgebra)
          signRMatrix := by
  have hx : (sigma ⊗ₜ[ℚ] (1 : SignAlgebra ⊗[ℚ] SignAlgebra)) *
      (sigma ⊗ₜ[ℚ] (1 : SignAlgebra ⊗[ℚ] SignAlgebra)) = 1 := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one,
      Algebra.TensorProduct.one_def]
  have hy : ((1 : SignAlgebra) ⊗ₜ[ℚ] (sigma ⊗ₜ[ℚ] (1 : SignAlgebra))) *
      ((1 : SignAlgebra) ⊗ₜ[ℚ] (sigma ⊗ₜ[ℚ] (1 : SignAlgebra))) = 1 := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one,
      Algebra.TensorProduct.one_def]
  have hz : ((1 : SignAlgebra) ⊗ₜ[ℚ] ((1 : SignAlgebra) ⊗ₜ[ℚ] sigma)) *
      ((1 : SignAlgebra) ⊗ₜ[ℚ] ((1 : SignAlgebra) ⊗ₜ[ℚ] sigma)) = 1 := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one,
      Algebra.TensorProduct.one_def]
  have hyz : ((1 : SignAlgebra) ⊗ₜ[ℚ] (sigma ⊗ₜ[ℚ] sigma)) =
      ((1 : SignAlgebra) ⊗ₜ[ℚ] (sigma ⊗ₜ[ℚ] (1 : SignAlgebra))) *
        ((1 : SignAlgebra) ⊗ₜ[ℚ] ((1 : SignAlgebra) ⊗ₜ[ℚ] sigma)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hc := two_mul_half (SignAlgebra ⊗[ℚ] (SignAlgebra ⊗[ℚ] SignAlgebra))
  simp only [signRMatrix_eq, map_mul, map_add, map_sub, map_one, AlgHom.commutes,
    Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, comul_sigma,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.coe_id, id_eq, hyz]
  grind

/-- Example in the setting of the source, with an `R`-matrix other than `1 ⊗ 1`: the group
algebra `ℚ[ℤ/2]` with `R = ½ (1 ⊗ 1 + σ ⊗ 1 + 1 ⊗ σ - σ ⊗ σ)`, the ribbon element `v = 1` and the
pivotal element `g = σ`.  Here `R₂₁ R = R² = 1`, so that `Δ v = v ⊗ v` for `v = 1`, and the
Drinfeld element is `u = Σ S(r') r = ½ (1 + σ + σ - 1) = σ = g v`. -/
noncomputable def signRibbon : RibbonStructure ℚ SignAlgebra where
  rMatrix := signRMatrix
  isUnit_rMatrix := ⟨⟨signRMatrix, signRMatrix, signRMatrix_mul_self, signRMatrix_mul_self⟩, rfl⟩
  comul_comm x := by rw [comm_comul, mul_comm]
  comul_map_left := map_comul_signRMatrix
  comul_map_right := map_id_comul_signRMatrix
  ribbon := 1
  ribbon_mul_comm x := by rw [Units.val_one, one_mul, mul_one]
  antipode_ribbon := by rw [Units.val_one, antipode_one]
  comul_ribbon := by
    rw [Units.val_one, Bialgebra.comul_one, comm_signRMatrix, signRMatrix_mul_self, mul_one]
    exact Algebra.TensorProduct.one_def
  pivotal := pivotalSigma
  pivotal_mul_ribbon := by
    show sigma * ((1 : SignAlgebraˣ) : SignAlgebra) = _
    rw [Units.val_one, mul_one, comm_signRMatrix, signRMatrix, map_smul, map_smul, map_sub,
      map_add, map_add, map_sub, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
      LinearMap.mul'_apply, LinearMap.mul'_apply, antipode_one, antipode_sigma,
      LinearMap.id_apply, LinearMap.id_apply, mul_one, mul_one, one_mul, sigma_mul_sigma,
      show (1 : SignAlgebra) + sigma + sigma - 1 = (2 : ℚ) • sigma by rw [two_smul]; abel,
      smul_smul]
    norm_num

/-- Value. The `R`-matrix of `signRibbon` pairs the sign character with itself to `-1`. -/
theorem signRibbon_rMatrix_sign_sign :
    Algebra.TensorProduct.lift sign sign (fun _ _ => Commute.all _ _) signRibbon.rMatrix = -1 := by
  show Algebra.TensorProduct.lift sign sign (fun _ _ => Commute.all _ _) signRMatrix = -1
  rw [signRMatrix, map_smul, map_sub, map_add, map_add, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, sign_sigma, map_one]
  norm_num

/-- Existence. `ℚ[ℤ/2]` has a ribbon structure whose `R`-matrix is not trivial on the pair of
sign characters. -/
theorem exists_ribbonStructure_sign_sign :
    ∃ S : RibbonStructure ℚ SignAlgebra,
      Algebra.TensorProduct.lift sign sign (fun _ _ => Commute.all _ _) S.rMatrix = -1 :=
  ⟨signRibbon, signRibbon_rMatrix_sign_sign⟩

/-- Value. The `R`-matrix of `signRibbon` is not `1 ⊗ 1`, the `R`-matrix of `trivialRibbon`. -/
theorem signRibbon_rMatrix_ne_trivialRibbon_rMatrix :
    signRibbon.rMatrix ≠ trivialRibbon.rMatrix := by
  intro h
  have h1 := congrArg (Algebra.TensorProduct.lift sign sign fun _ _ => Commute.all _ _) h
  rw [signRibbon_rMatrix_sign_sign] at h1
  have h2 : Algebra.TensorProduct.lift sign sign (fun _ _ => Commute.all _ _)
      trivialRibbon.rMatrix = 1 := map_one _
  rw [h2] at h1
  norm_num at h1

/-- Value. The Drinfeld element `u = g v` of `signRibbon` is `σ`. -/
theorem signRibbon_pivotal_mul_ribbon :
    signRibbon.pivotal.val * (signRibbon.ribbon : SignAlgebra) = sigma :=
  mul_one sigma

/-- Fails. `σ ⊗ σ` is not the `R`-matrix of a ribbon structure of `ℚ[ℤ/2]`: it is invertible and
commutes with every `Δ x`, but `(Δ ⊗ id) (σ ⊗ σ) = σ ⊗ σ ⊗ σ` and `R₁₃ R₂₃ = σ ⊗ σ ⊗ 1`. -/
theorem not_exists_ribbonStructure_sigma_tmul_sigma :
    ¬ ∃ S : RibbonStructure ℚ SignAlgebra, S.rMatrix = sigma ⊗ₜ[ℚ] sigma := by
  rintro ⟨S, hS⟩
  have h := map_comul_rMatrix S (Bialgebra.counitAlgHom ℚ SignAlgebra)
    (Bialgebra.counitAlgHom ℚ SignAlgebra)
  rw [hS, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply, comul_sigma, Algebra.TensorProduct.lift_tmul, counit_sigma,
    AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, sigma_mul_sigma, mul_one] at h
  have h1 := congrArg (Algebra.TensorProduct.lift (AlgHom.id ℚ ℚ) sign
    fun _ _ => Commute.all _ _) h
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, sign_sigma, map_one,
    map_one] at h1
  norm_num at h1

end Sign

section Link

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

theorem assoc_symm_map_id_includeRight (t : U ⊗[k] U) :
    (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := U) (C := U) (D := U)).symm
      (Algebra.TensorProduct.map (AlgHom.id k U)
        (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) t) =
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k U) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

theorem assoc_symm_map_id_includeLeft (t : U ⊗[k] U) :
    (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := U) (C := U) (D := U)).symm
      (Algebra.TensorProduct.map (AlgHom.id k U)
        (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) t) =
    Algebra.TensorProduct.includeLeft (S := k) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- Link. The `R`-matrix of a ribbon structure is an `R`-matrix in the sense of
`HopfAlgebra.IsQuasitriangular`, and its ribbon element is a ribbon element in the sense of
`HopfAlgebra.IsRibbon`. -/
theorem isRibbon_rMatrix_ribbon (S : RibbonStructure k U) :
    IsRibbon S.rMatrix (S.ribbon : U) :=
  .of_antipode_eq
    { isUnit := S.isUnit_rMatrix
      comul_op := S.comul_comm
      comul_left := S.comul_map_left
      comul_right := by
        rw [S.comul_map_right, map_mul, assoc_symm_map_id_includeRight,
          assoc_symm_map_id_includeLeft] }
    S.ribbon.isUnit S.ribbon_mul_comm S.comul_ribbon S.antipode_ribbon

/-- Link. A ribbon structure is the same as an `R`-matrix `R` with a ribbon element `v` in the
sense of `HopfAlgebra.IsRibbon`, together with a pivotal element `g` such that `g v` is the
Drinfeld element of `R`. -/
theorem exists_ribbonStructure_iff_isRibbon (R : U ⊗[k] U) (v : U) (g : PivotalElement k U) :
    (∃ S : RibbonStructure k U, S.rMatrix = R ∧ (S.ribbon : U) = v ∧ S.pivotal = g) ↔
      IsRibbon R v ∧ g.val * v = drinfeldElement R := by
  constructor
  · rintro ⟨S, rfl, rfl, rfl⟩
    exact ⟨isRibbon_rMatrix_ribbon S, S.pivotal_mul_ribbon⟩
  · rintro ⟨h, hg⟩
    refine ⟨{ rMatrix := R
              isUnit_rMatrix := h.isQuasitriangular.isUnit
              comul_comm := h.isQuasitriangular.comul_op
              comul_map_left := h.isQuasitriangular.comul_left
              comul_map_right := ?_
              ribbon := h.isUnit.unit
              ribbon_mul_comm := h.commute
              antipode_ribbon := h.antipode_eq
              comul_ribbon := h.comul_mul
              pivotal := g
              pivotal_mul_ribbon := hg }, rfl, rfl, rfl⟩
    apply (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := U) (C := U)
      (D := U)).symm.injective
    rw [h.isQuasitriangular.comul_right, map_mul, assoc_symm_map_id_includeRight,
      assoc_symm_map_id_includeLeft]

/-- The two Drinfeld elements, `Σ S(r') r` written in the two ways of the library, agree. -/
theorem drinfeldElement_eq (R : U ⊗[k] U) :
    Hopf.drinfeldElement k R = drinfeldElement R := by
  induction R using TensorProduct.induction_on with
  | zero => simp [Hopf.drinfeldElement, drinfeldElement]
  | tmul a b => simp [Hopf.drinfeldElement, drinfeldElement]
  | add x y hx hy =>
    simp only [Hopf.drinfeldElement, drinfeldElement, map_add] at hx hy ⊢
    rw [hx, hy]

/-- An `R`-matrix and a ribbon element in the sense of `HopfAlgebra.IsRibbon` form a ribbon
element in the sense of `Hopf.IsRibbonElement`. -/
theorem isRibbonElement_of_isRibbon {R : U ⊗[k] U} {v : U} (h : IsRibbon R v) :
    Hopf.IsRibbonElement k R v := by
  have hq := h.isQuasitriangular
  refine Hopf.IsUniversalRMatrix.isRibbonElement_of_antipode_eq
    { isUnit := hq.isUnit
      mul_comul := fun x => (hq.comul_op x).symm
      comul_fst := ?_
      comul_snd := ?_ } h.isUnit (fun x => h.commute x) h.comul_mul h.antipode_eq
  · rw [← Hopf.comulFst_apply]
    exact hq.comul_left
  · rw [← Hopf.comulSnd_apply]
    exact hq.comul_right

/-- The bundled pivotal element is no restriction: every `R`-matrix with a ribbon element
underlies exactly one ribbon structure, whose pivotal element is `u v⁻¹`, which is group-like and
conjugation by which is `S²`. -/
theorem existsUnique_ribbonStructure_of_isRibbon {R : U ⊗[k] U} {v : U} (h : IsRibbon R v) :
    ∃! S : RibbonStructure k U, S.rMatrix = R ∧ (S.ribbon : U) = v := by
  have hp := (isRibbonElement_of_isRibbon h).isPivotalElem_balancingElement
  let g : PivotalElement k U :=
    { val := Hopf.balancingElement k R v
      isGroupLikeElem := hp.isGroupLikeElem
      antipode_antipode := hp.antipode_antipode }
  have hg : g.val * v = drinfeldElement R :=
    (Hopf.balancingElement_mul h.isUnit).trans (drinfeldElement_eq R)
  obtain ⟨S, hR, hv, hS⟩ := (exists_ribbonStructure_iff_isRibbon R v g).2 ⟨h, hg⟩
  refine ⟨S, ⟨hR, hv⟩, ?_⟩
  rintro T ⟨hTR, hTv⟩
  have e : T.pivotal.val = S.pivotal.val := by
    have hT := T.pivotal_mul_ribbon
    rw [hTR, hTv] at hT
    have hS' := S.pivotal_mul_ribbon
    rw [hR, hv] at hS'
    exact h.isUnit.mul_right_cancel (hT.trans hS'.symm)
  have hu : T.ribbon = S.ribbon := Units.ext (hTv.trans hv.symm)
  have hm : T.rMatrix = S.rMatrix := hTR.trans hR.symm
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _⟩, _⟩ := T
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _⟩, _⟩ := S
  cases e
  cases hu
  cases hm
  rfl

end Link

section CyclicThree

open Hadic.FunctionMonoid

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The pivotal element `1` of the Hopf algebra of functions on `ℤ/3`. -/
noncomputable def pivotalOneFun : PivotalElement ℂ (Multiplicative (ZMod 3) → ℂ) where
  val := 1
  isGroupLikeElem := IsGroupLikeElem.one
  antipode_antipode x := funext fun a => by
    change x a⁻¹⁻¹ = 1 * x a * 1
    rw [inv_inv, one_mul, mul_one]

theorem cyclicThreeChar_mul_inv (x y : Multiplicative (ZMod 3)) :
    cyclicThreeChar x y * star (cyclicThreeChar x y) = 1 := by
  rw [mul_comm, star_cyclicThreeChar_mul]

/-- Example with a monodromy `R₂₁ R` other than `1`: the Hopf algebra of functions on `ℤ/3` over
`ℂ` (the group algebra of the dual group) has a ribbon structure with the `R`-matrix
`Σ ω^{xy} δ_x ⊗ δ_y` of the bicharacter `ω^{xy}`, `ω` a primitive cube root of unity, with ribbon
element the Drinfeld element `u(a) = ω^{-a²}` and pivotal element `1`. -/
theorem exists_ribbonStructure_cyclicThree :
    ∃ S : RibbonStructure ℂ (Multiplicative (ZMod 3) → ℂ),
      S.rMatrix = ofFun₂ cyclicThreeChar ∧
        (S.ribbon : Multiplicative (ZMod 3) → ℂ) = (fun a => cyclicThreeChar a a⁻¹) ∧
        S.pivotal.val = 1 :=
  let ⟨S, h₁, h₂, h₃⟩ := (exists_ribbonStructure_iff_isRibbon (ofFun₂ cyclicThreeChar)
    (fun a => cyclicThreeChar a a⁻¹) pivotalOneFun).2
    ⟨isRibbon_ofFun₂ cyclicThreeChar_mul_inv cyclicThreeChar_mul_left cyclicThreeChar_mul_right,
      (one_mul _).trans (drinfeldElement_ofFun₂ cyclicThreeChar).symm⟩
  ⟨S, h₁, h₂, h₃ ▸ rfl⟩

theorem cubeRoot_ne_one : cubeRoot ≠ 1 := fun h =>
  star_cubeRoot_ne (by rw [h, star_one])

/-- Value. The monodromy `R₂₁ R` of every ribbon structure on the functions on `ℤ/3` with the
`R`-matrix of the bicharacter `ω^{xy}` is the function `(x, y) ↦ ω^{2xy}`: at the generator it is
`ω² ≠ 1`, and its square is `ω ≠ 1` there.  So the law `Δ v · R₂₁ R = v ⊗ v` differs on this
example from the law with the inverse monodromy. -/
theorem eval₂_monodromy_cyclicThree (S : RibbonStructure ℂ (Multiplicative (ZMod 3) → ℂ))
    (hS : S.rMatrix = ofFun₂ cyclicThreeChar) :
    eval₂ ℂ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Algebra.TensorProduct.comm ℂ _ _ S.rMatrix * S.rMatrix) = cubeRoot ^ 2 := by
  have e : Algebra.TensorProduct.comm ℂ _ _ (ofFun₂ cyclicThreeChar) =
      TensorProduct.comm ℂ _ _ (ofFun₂ cyclicThreeChar) := rfl
  rw [hS, map_mul, e, eval₂_comm, eval₂_ofFun₂, cyclicThreeChar_ofAdd_one, pow_two]

/-- Value. The monodromy of such a ribbon structure is not `1`, and neither is its square. -/
theorem monodromy_cyclicThree_ne_one (S : RibbonStructure ℂ (Multiplicative (ZMod 3) → ℂ))
    (hS : S.rMatrix = ofFun₂ cyclicThreeChar) :
    Algebra.TensorProduct.comm ℂ _ _ S.rMatrix * S.rMatrix ≠ 1 ∧
      (Algebra.TensorProduct.comm ℂ _ _ S.rMatrix * S.rMatrix) ^ 2 ≠ 1 := by
  have h := eval₂_monodromy_cyclicThree S hS
  have h3 := cubeRoot_pow_three
  constructor
  · intro h1
    rw [h1, map_one] at h
    exact cubeRoot_ne_one (by linear_combination cubeRoot * h + h3)
  · intro h1
    have h2 := congrArg (eval₂ ℂ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) h1
    rw [map_pow, h, map_one] at h2
    exact cubeRoot_ne_one (by linear_combination h2 - cubeRoot * h3)

/-- Value. With the pivotal element `1`, the ribbon element of such a ribbon structure is the
Drinfeld element: at the generator it is `ω^{-1} = ω²`.  The law of `Δ v` then reads
`v(g²) · ω² = ω² · ω² = ω = v(g)²` at a pair of generators, whereas `v(g)² · ω² = 1 ≠ v(g²)`. -/
theorem ribbon_cyclicThree_apply (S : RibbonStructure ℂ (Multiplicative (ZMod 3) → ℂ))
    (hS : S.rMatrix = ofFun₂ cyclicThreeChar) (hg : S.pivotal.val = 1) :
    (S.ribbon : Multiplicative (ZMod 3) → ℂ) (Multiplicative.ofAdd 1) = cubeRoot ^ 2 := by
  have h := S.pivotal_mul_ribbon
  rw [hg, one_mul, hS] at h
  have h2 := congrFun (h.trans (drinfeldElement_ofFun₂ cyclicThreeChar)) (Multiplicative.ofAdd 1)
  rw [h2, cyclicThreeChar_ofAdd_one_inv]

end CyclicThree

end HopfAlgebra.RibbonStructureSanity
