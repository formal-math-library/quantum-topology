/-
The dichromatic invariant of the identity functor of a modular category.
-/
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.PivotalFunctorDual
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal
import Canon.QuantumInvariant.Broda.Proofs
import Canon.QuantumInvariant.Dichromatic.Statements

/-!
# The dichromatic invariant of the identity functor of a modular category

For a modular category every component of a link with dots carries the Kirby colour, so the
dichromatic invariant of the identity functor is a normalisation of Broda's number, and this
number is a power of the central charge.

## Main results

* `Dichromatic.kirbyEvaluation_id`: the evaluation for the identity functor is the sum over the
  colourings by simple objects.
* `Dichromatic.isInvariant_id_iff_stateSum_of_hasTrivialMugerCenter`.
-/

universe w v u

noncomputable section

namespace Dichromatic

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev
open scoped Manifold ContDiff

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

omit [Preadditive C] [Linear k C] [BraidedCategory C] in
/-- The identity functor of a pivotal category is pivotal. -/
theorem isPivotalFunctor_id [PivotalCategoryB C] : IsPivotalFunctor (𝟭 C) := by
  have hp : ∀ X : C, Functor.Monoidal.mapExactPairing (𝟭 C) X (Xᘁ : C) =
      HasRightDual.exact (X := X) := fun X => by
    have ext : ∀ p q : ExactPairing X (Xᘁ : C), p.coevaluation' = q.coevaluation' →
        p.evaluation' = q.evaluation' → p = q := by
      rintro ⟨⟩ ⟨⟩ h h'
      cases h
      cases h'
      rfl
    refine ext _ _ ?_ ?_
    · change Functor.LaxMonoidal.ε (𝟭 C) ≫ η_ X (Xᘁ : C) ≫
        Functor.OplaxMonoidal.δ (𝟭 C) X (Xᘁ : C) = η_ X (Xᘁ : C)
      simp
    · change Functor.LaxMonoidal.μ (𝟭 C) (Xᘁ : C) X ≫ ε_ X (Xᘁ : C) ≫
        Functor.OplaxMonoidal.η (𝟭 C) = ε_ X (Xᘁ : C)
      simp
  have hid : ∀ X : C, mapRightDualIso (𝟭 C) X = Iso.refl (Xᘁ : C) := fun X => by
    rw [mapRightDualIso, hp]
    ext
    exact rightAdjointMate_id
  refine isPivotalFunctor_iff.2 fun X => ?_
  simp [mapDoubleDualIso, hid]

omit [Linear k C] in
/-- The invariant of a coloured closed braid depends only on the objects that colour the
components. -/
theorem colouredTrace_congr {I J : Type*} (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V]
    (V' : J → C) [HasBiproduct V'] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (col : Component w → I) (col' : Component w → J) (h : ∀ c, V (col c) = V' (col' c)) :
    braidClosureValue.colouredTrace θ V w col = braidClosureValue.colouredTrace θ V' w col' := by
  rw [colouredTrace_eq_cutTrace, colouredTrace_eq_cutTrace,
    cutTrace_congr_retract θ w (fun c => V (col c)) _ _ (fun c => biproduct.ι_π_self _ _)
      (fun c => eqToHom (h c) ≫ biproduct.ι V' (col' c))
      (fun c => biproduct.π V' (col' c) ≫ eqToHom (h c).symm) fun c => by simp]
  exact congrArg _ (funext fun c => by simp)

/-- For the identity functor every component carries the Kirby colour of the category, dotted or
not: the evaluation is the sum over the colourings by simple objects. -/
theorem kirbyEvaluation_id [PivotalCategoryB C] (θ : 𝟭 C ≅ 𝟭 C)
    (hdim : ∀ X : C, PivotalCategoryB.scalarDim k X = ribbonScalarDim k θ X)
    [Fintype (SimpleClass C)] [HasBiproduct (colour (C := C) (𝟭 C))]
    [HasBiproduct fun a : SimpleClass C => a.out]
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (d : Set (Component w)) :
    kirbyEvaluation k θ (𝟭 C) w d =
      braidClosureValue.kirbySum k θ (fun a : SimpleClass C => a.out) w := by
  classical
  let ψ : (Component w → SimpleClass C) → Component w → SimpleClass C ⊕ SimpleClass C :=
    fun g c => if c ∈ d then Sum.inl (g c) else Sum.inr (g c)
  have hψ : ∀ g c, Sum.elim id id (ψ g c) = g c := fun g c => by
    by_cases hc : c ∈ d <;> simp [ψ, hc]
  have hV : ∀ g c, colour (𝟭 C) (ψ g c) = (g c).out := fun g c => by
    by_cases hc : c ∈ d <;> simp [ψ, hc, colour]
  rw [kirbyEvaluation, colourEvaluation, braidClosureValue.kirbySum]
  refine (Fintype.sum_of_injective ψ (fun g g' h => funext fun c => ?_) _ _ (fun col hcol => ?_)
    fun g => ?_).symm
  · rw [← hψ g c, ← hψ g' c, h]
  · refine if_neg fun hP => hcol ⟨fun c => Sum.elim id id (col c), funext fun c => ?_⟩
    have := hP c
    by_cases hc : c ∈ d <;> rcases hcc : col c with a | a <;> simp_all [ψ]
  · rw [if_pos fun c => by by_cases hc : c ∈ d <;> simp [ψ, hc],
      colouredTrace_congr θ (colour (𝟭 C)) (fun a : SimpleClass C => a.out) w (ψ g) g (hV g)]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hc : c ∈ d <;> simp [ψ, hc, weight, hdim]

variable [IsAlgClosed k]

omit [RightRigidCategory C] in
/-- In a fusion category with trivial Müger centre a twist is the identity on every transparent
object. -/
theorem twist_app_eq_id_of_mugerCenter {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (hZ : HasTrivialMugerCenter C) {Y : C} (hY : mugerCenter C Y) : θ.hom.app Y = 𝟙 Y := by
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hZ Y hY
  have hpt : θ.hom.app b.pt = 𝟙 b.pt := by
    refine hb.isColimit.hom_ext fun i => ?_
    simpa [hθ.app_unit] using θ.hom.naturality (b.ι i.as)
  have h := θ.hom.naturality e.hom
  simp only [Functor.id_obj, Functor.id_map, hpt, Category.comp_id] at h
  exact (cancel_mono e.hom).1 (h.symm.trans (Category.id_comp e.hom).symm)

/-- In a category with trivial Müger centre the transparent part of the Kirby colour is the
unit object. -/
theorem transparentDim_id_of_hasTrivialMugerCenter [PivotalCategoryB C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsPremodular k θ)
    (hdim : ∀ X : C, PivotalCategoryB.scalarDim k X = ribbonScalarDim k θ X)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hZ : HasTrivialMugerCenter C) :
    transparentDim k θ (𝟭 C) = 1 := by
  classical
  have := hC.1
  have := IsFusion.simple_unit k C
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hu : mugerCenter C (SimpleClass.unit k C).out := fun Y _ => by
    have := doubleBraiding_naturality_left u.hom Y
    rw [centralize_unit_left Y, Category.comp_id] at this
    exact ((cancel_mono (u.hom ▷ Y)).1 (by rw [Category.id_comp, Category.assoc, ← this]))
  have hsplit := fun (X : C) (hX : Simple X) (f : X ⟶ X) =>
    ((hS X hX).exists_smul_id_eq f).imp fun _ h => h.symm
  have hnT : ∀ a : SimpleClass C, a ≠ SimpleClass.unit k C → ¬ mugerCenter C a.out :=
    fun a ha hT => by
      obtain ⟨f⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hZ a.out inferInstance hT
      exact ha (SimpleClass.eq_of_nonempty_out_iso ⟨f ≪≫ u.symm⟩)
  rw [transparentDim, finsum_eq_single _ (SimpleClass.unit k C) fun a ha => by
      rw [transparentPart, if_neg (hnT a ha), zero_mul],
    transparentPart, if_pos hu, imageKirbyColour, ribbonScalarDim_unit_out k θ hC.2.1, mul_one,
    finsum_eq_single _ (SimpleClass.unit k C) fun b hb => by
      rw [Functor.id_obj, SimpleClass.finrank_hom_out k hsplit, if_neg (Ne.symm hb), Nat.cast_zero,
        mul_zero],
    Functor.id_obj, SimpleClass.finrank_hom_out k hsplit, if_pos rfl, Nat.cast_one, mul_one, hdim,
    ribbonScalarDim_unit_out k θ hC.2.1]

/-- **The identity functor of a modular category gives the Crane–Yetter state sum
(Bärenz–Barrett).**

Route: as every component carries `Ω`, the invariant is Broda's number renormalised; surgery on
a link with dots is surgery on a zero-framed unlink whose number of circles is the nullity `ν` of
the linking matrix, and `χ = 2 - h₁ + h₂ - ν`
(`Kirby.IsDottedPresentation.exists_unlink_surgery`); the value of the link and the state sum are
those of Proposition 6.2 of Crane, Kauffman and Yetter (`Broda.value_eq_zpow_linkingMatrix`,
`Broda.isInvariant_iff_of_hasTrivialMugerCenter_proved`). -/
theorem isInvariant_id_iff_stateSum_of_hasTrivialMugerCenter {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hZ : HasTrivialMugerCenter C)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    ∃ z : k, (∀ z' : k, HandleCalculus.IsCraneYetterInvariant k θ W o z' ↔ z' = z) ∧
      ∀ z' : k, IsInvariant k θ (𝟭 C) W o z' ↔ z' = z := by
  let : PivotalCategoryB C := twistPivotal θ hC.2.1
  classical
  have := hC.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have hS : ∀ X : C, Simple X → IsSimpleObject k X := fun X _ => by
    have := IsLocallyFinite.finite_hom (k := k) X X
    exact (isSimpleObject_iff_finrank X).2 (finrank_endomorphism_simple_eq_one k X)
  have hdim : ∀ X : C, PivotalCategoryB.scalarDim k X = ribbonScalarDim k θ X := fun X =>
    hC.2.scalarDim_twistPivotal k X
  obtain ⟨-, h4, hN, hprod, hmain⟩ :=
    Broda.isInvariant_iff_of_hasTrivialMugerCenter_proved θ hC hS hZ
  obtain ⟨x, hx⟩ :=
    IsAlgClosed.exists_pow_nat_eq (gaussSum k θ 1 * gaussSum k θ (-1)) two_pos
  have hx2 : x ^ 2 = premodularDim k θ := hx.trans (hN.trans hprod).symm
  have hN0 : premodularDim k θ ≠ 0 := h4.2.2
  have hx0 : x ≠ 0 := fun h => hN0 (by simp [← hx2, h])
  obtain ⟨y, hy⟩ : ∃ y, x * y = gaussSum k θ 1 :=
    ⟨gaussSum k θ 1 / x, mul_div_cancel₀ _ hx0⟩
  have hdim4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨⟨s, hs⟩, hstate⟩ := hmain x y hx hy W o
  obtain ⟨-, ⟨T₀, hT₀⟩, hsum⟩ := hstate s hs
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hkd : kirbyDim k C = premodularDim k θ := by
    rw [kirbyDim, premodularDim, if_pos hC, premodularDimAux]
    exact finsum_congr fun a => by rw [hdim]
  have htd := transparentDim_id_of_hasTrivialMugerCenter θ hC hdim hS hZ
  have hval : ∀ (n m : ℕ) (w : List (Fin (n - 1) × Bool))
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (e : Fin m → Component w) (d : Set (Fin m))
      (i₁ : Fintype (SimpleClass C)) (i₂ : Fintype (SimpleClass C))
      (hb : HasBiproduct (colour (𝟭 C))),
      Braid.IsFramedClosure w L e → Kirby.IsDottedPresentation L d W o →
      @linkInvariant k _ C _ _ _ _ _ _ C _ _ _ _ _ _ θ (𝟭 C) i₁ i₂ hb n w (e '' d) =
        x ^ AlgebraicTopology.eulerCharacteristic W * y ^ s *
          premodularDim k θ ^ (1 - AlgebraicTopology.eulerCharacteristic W) := by
    intro n m w L e d i₁ i₂ hb he hP
    obtain rfl := Subsingleton.elim i₁ i₂
    obtain ⟨U, N, hU, hU0, hUN, hLN, hχ⟩ := hP.exists_unlink_surgery
    have hsig := (Manifold.existsUnique_isSignature (k := 1) hdim4 o).unique hs hP.isSignature
    have hv := Broda.value_eq_zpow_linkingMatrix θ hC hS hZ hx hy he hU hU0 hUN hLN
    rw [← hsig] at hv
    obtain ⟨F, hF, hFN⟩ := Broda.exists_isFramedClosure_isSurgeryPresentation he hLN
    have hν := Braid.nullity_eq_numComponents hF hU hU0 hFN hUN
    have hcard : Fintype.card (Component w) = d.ncard + dᶜ.ncard := by
      rw [← Fintype.card_congr (Equiv.ofBijective e he.bijective), Fintype.card_fin,
        Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [Broda.IsInvariant.value, hν, hcard] at hv
    rw [linkInvariant, kirbyEvaluation_id θ hdim w (e '' d), hkd, htd, mul_one,
      Set.ncard_image_of_injective d he.bijective.injective,
      ← Set.image_compl_eq he.bijective,
      Set.ncard_image_of_injective dᶜ he.bijective.injective, hχ]
    rw [← hv, ← hx2]
    simp only [← zpow_natCast x 2, ← zpow_mul, ← zpow_natCast]
    generalize braidClosureValue.kirbySum k θ (fun b : SimpleClass C => b.out) w = K
    rw [div_eq_mul_inv, ← zpow_add₀ hx0, ← zpow_neg,
      show ∀ p q r t : k, p * (K * q * r) * t = K * (p * q * r * t) from fun p q r t => by ring,
      ← zpow_add₀ hx0, ← zpow_add₀ hx0, ← zpow_add₀ hx0]
    congr 2
    push_cast
    ring
  refine ⟨x ^ AlgebraicTopology.eulerCharacteristic W * y ^ s *
      premodularDim k θ ^ (1 - AlgebraicTopology.eulerCharacteristic W),
    fun z' => ⟨?_, fun h => ⟨T₀, _, hT₀, (hsum T₀ hT₀ _).2 rfl, h⟩⟩, fun z' => ?_⟩
  · rintro ⟨T, t, hT, ht, rfl⟩
    rw [(hsum T hT t).1 ht]
  constructor
  · rintro ⟨-, -, -, -, -, -, -, -, -, -, -, n, w, m, L, e, d, he, hP, i₁, i₂, hb, rfl⟩
    exact hval n m w L e d i₁ i₂ hb he hP
  · rintro rfl
    obtain ⟨m, L, d, hP⟩ := Kirby.exists_isDottedPresentation o
    obtain ⟨n, w, e, he⟩ := L.exists_isFramedClosure
    have := Fintype.ofFinite (SimpleClass C)
    exact ⟨{ hC.1, isSpherical_twistPivotal hC.2 with }, inferInstance, inferInstance,
      ⟨hC, isPivotalFunctor_id⟩, fun Y hY => twist_app_eq_id_of_mugerCenter hC.2.1 hZ hY,
      hS, hS, hkd ▸ hN0, hN0, htd ▸ one_ne_zero, ModelWithCorners.Boundaryless.boundary_eq_empty,
      n, w, m, L, e, d, he, hP, this, this,
      inferInstance, (hval n m w L e d this this inferInstance he hP).symm⟩

end Dichromatic

end
