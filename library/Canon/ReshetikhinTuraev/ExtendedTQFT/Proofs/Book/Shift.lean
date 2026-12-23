/-
The values of a field theory on two closed 2-cells over one connected manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.Locality.Gluing
import Canon.Lemmas.BordismPresentation.Signature.Locality.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.Assembly
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.EmptySpace

/-!
# Closed 2-cells over one connected manifold

Two closed 2-cells of a componentwise-signature bordism bicategory over one connected manifold
differ by a power of the anomaly, a loop of weight `-1` on a wire of one of them.  So the value of
a field theory on one is that on the other times a power of the value of the anomaly, and the
exponent is the difference of their weights.

## Main results

* `PlanarBook.exists_shiftsBy_comp`: a shift inside of a composite is a shift of the composite.
* `PlanarBook.eq_comp_wire`: a closed 2-cell of weight zero from another one with a wire.
* `PlanarBook.isClosedValue_of_bordismClass_eq`: its value.
-/

open CategoryTheory Bicategory FinSemisimpleLinCat
open BordismB BordismB.CSig BordismPresentation.Signature
open ReshetikhinTuraev.ExtendedTheory
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherProofs.PlanarBook

section Weights

variable {A A' : Obj} {f g : CSig.Hom A A'} {x y : TwoHom f g}

/-- A shift changes the weight by its sum over all components. -/
theorem weight_top_eq_add {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ y.bordism.carrier}
    {s : ConnectedComponents x.bordism.carrier →₀ ℤ} (h : ShiftsBy ψ s) :
    y.weight ⊤ = x.weight ⊤ + componentSum s Set.univ := by
  obtain ⟨n, hn⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊤ (by simp)
  have h' := (h.2 ⊤ ⊤ (by simp) (by simp) (fun _ => Iff.rfl) n).1 hn
  rw [x.weight_eq (D := ⊤) isClosed_univ (fun _ => Iff.rfl) hn,
    y.weight_eq (D := ⊤) isClosed_univ (fun _ => Iff.rfl) h']
  rfl

/-- Representatives of one class have one weight. -/
theorem weight_top_congr (h : TwoClass.mk x = TwoClass.mk y) : x.weight ⊤ = y.weight ⊤ := by
  obtain ⟨ψ, hψ⟩ := (isRelated_of_mk_eq_mk h).exists_shiftsBy
  rw [weight_top_eq_add hψ, componentSum_zero, add_zero]

end Weights

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}

section Shifts

variable {a b c d : B.toSymMonBicat.carrier}

/-- **A shift inside of a composite** is a shift of the composite with the same sum. -/
theorem exists_shiftsBy_comp {f g h : a ⟶ b} (α : f ⟶ g) (β : g ⟶ h) {κ : g ⟶ g}
    {u : ConnectedComponents (B.hom g).bordism.carrier →₀ ℤ} (hκ : IsSeamShift (B.hom₂ κ) u)
    {x y : TwoHom (B.hom f) (B.hom h)} (hx : TwoClass.mk x = B.hom₂ (α ≫ β))
    (hy : TwoClass.mk y = B.hom₂ (α ≫ κ ≫ β)) :
    ∃ ψ s, ShiftsBy (x := x) (y := y) ψ s ∧ componentSum s Set.univ = componentSum u Set.univ := by
  obtain ⟨p, q, z, hp, hq, hz, hg⟩ := B.bicategoryCells.isVComp α β
  obtain ⟨p', q', z', hp', hq', hz', hg'⟩ := B.bicategoryCells.isVComp α (κ ≫ β)
  obtain ⟨j₁, j₂, i₁, i₂, G⟩ := exists_isGluedBy hg
  obtain ⟨j₁', j₂', i₁', i₂', G'⟩ := exists_isGluedBy hg'
  obtain ⟨r, ρ, hρ⟩ := hasAllShifts _ _ q (pushComponents (continuous_sourcePoint q) u)
  have hr := hκ.hom₂_comp_left (fun _ _ => weightsDetermine _ _) (fun _ _ => gluingLocality _ _)
    hq hρ
  obtain ⟨σ, hσ⟩ := (isRelated_of_mk_eq_mk (hp.trans hp'.symm)).exists_shiftsBy
  obtain ⟨τ, hτ⟩ := (isRelated_of_mk_eq_mk (hr.symm.trans hq'.symm)).exists_shiftsBy
  obtain ⟨Φ, hΦ⟩ := G.exists_shiftsBy (gluingLocality _ _) G' hσ (hρ.trans hτ)
  obtain ⟨e, he⟩ := (isRelated_of_mk_eq_mk (hx.trans hz.symm)).exists_shiftsBy
  obtain ⟨e', he'⟩ := (isRelated_of_mk_eq_mk (hz'.trans hy.symm)).exists_shiftsBy
  refine ⟨_, _, (he.trans hΦ).trans he', ?_⟩
  simp only [componentSum_add, componentSum_pushComponents_univ, componentSum_zero, zero_add,
    add_zero]

/-- The powers of a shift are shifts by the multiples. -/
theorem exists_isSeamShift_zpow {f : a ⟶ b} (ξ : Aut f)
    {u : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ} (h : IsSeamShift (B.hom₂ ξ.hom) u)
    (n : ℤ) : ∃ v, IsSeamShift (B.hom₂ (ξ ^ n).hom) v ∧
      componentSum v Set.univ = n * componentSum u Set.univ := by
  have hcomp := fun {κ κ' : f ⟶ f} {u u' : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ}
      (hκ : IsSeamShift (B.hom₂ κ) u) (hκ' : IsSeamShift (B.hom₂ κ') u') =>
    hκ.comp (fun _ _ => weightsDetermine _ _) (fun _ _ => gluingLocality _ _) hasAllShifts hκ'
  have hinv : IsSeamShift (B.hom₂ (ξ⁻¹ : Aut f).hom) (-u) := by
    obtain ⟨κ, hκ⟩ := exists_seamShiftCell hasAllShifts f (-u)
    have h1 := hcomp h hκ
    rw [add_neg_cancel] at h1
    have h2 := h1.unique (fun _ _ => weightsDetermine _ _) (fun _ _ => gluingLocality _ _)
      hasAllShifts (isSeamShift_id f)
    obtain rfl : κ = ξ.inv := (Iso.inv_hom_id_assoc ξ κ).symm.trans
      ((congrArg (ξ.inv ≫ ·) h2).trans (Category.comp_id _))
    exact hκ
  induction n using Int.induction_on with
  | zero => exact ⟨0, isSeamShift_id f, by rw [componentSum_zero, zero_mul]⟩
  | succ n ih =>
    obtain ⟨v, hv, hs⟩ := ih
    refine ⟨u + v, ?_, by rw [componentSum_add, hs]; ring⟩
    rw [zpow_add_one]
    exact hcomp h hv
  | pred n ih =>
    obtain ⟨v, hv, hs⟩ := ih
    refine ⟨-u + v, ?_, by rw [componentSum_add, componentSum_neg, hs]; ring⟩
    rw [zpow_sub_one]
    exact hcomp hinv hv

/-- A shift of a wire has the sum of the shift. -/
theorem exists_isSeamShift_wire {κ : 𝟙 b ⟶ 𝟙 b}
    {u : ConnectedComponents (B.hom (𝟙 b)).bordism.carrier →₀ ℤ} (h : IsSeamShift (B.hom₂ κ) u)
    (p : a ⟶ b) (q : b ⟶ d) : ∃ v, IsSeamShift (B.hom₂ (p ◁ (κ ▷ q))) v ∧
      componentSum v Set.univ = componentSum u Set.univ := by
  have hr := h.hcomp (fun _ _ => weightsDetermine _ _) horizontalGluingLocality
    (isSeamShift_id q)
  rw [show (κ ▷ q) ≫ (𝟙 b ◁ 𝟙 q) = κ ▷ q by simp] at hr
  have hl := (isSeamShift_id p).hcomp (fun _ _ => weightsDetermine _ _)
    horizontalGluingLocality hr
  rw [show (𝟙 p ▷ (𝟙 b ≫ q)) ≫ (p ◁ (κ ▷ q)) = p ◁ (κ ▷ q) by simp] at hl
  refine ⟨_, hl, ?_⟩
  simp only [componentSum_add, componentSum_pushComponents_univ, componentSum_zero, zero_add,
    add_zero]

/-- **A 2-cell of weight zero over a connected bordism** is any other 2-cell over it with a power
of a loop of weight `-1` on a wire. -/
theorem eq_comp_wire {f h : a ⟶ d} {p : a ⟶ b} {q : b ⟶ d} {η : f ⟶ h}
    (α : f ⟶ p ≫ 𝟙 b ≫ q) (β : p ≫ 𝟙 b ≫ q ⟶ h) (ξ : Aut (𝟙 b))
    (hξ : (B.hom₂ ξ.hom).bordismClass = (B.hom₂ (𝟙 (𝟙 b))).bordismClass)
    {ζ : TwoHom (B.hom (𝟙 b)) (B.hom (𝟙 b))} (hζ : TwoClass.mk ζ = B.hom₂ ξ.hom)
    (hw : ζ.weight ⊤ = -1) {x y : TwoHom (B.hom f) (B.hom h)} (hx : TwoClass.mk x = B.hom₂ η)
    (hx0 : x.weight ⊤ = 0) [PreconnectedSpace x.bordism.carrier]
    (hy : TwoClass.mk y = B.hom₂ (α ≫ β))
    (hxy : (B.hom₂ η).bordismClass = (B.hom₂ (α ≫ β)).bordismClass) :
    η = α ≫ (p ◁ ((ξ ^ y.weight ⊤).hom ▷ q)) ≫ β := by
  obtain ⟨u, hu⟩ := exists_isSeamShift hξ
  have hu1 : componentSum u Set.univ = -1 := by
    obtain ⟨e, k, ψ, hk, h0, -, hψ⟩ := id hu
    have h1 := weight_top_eq_add hψ
    rw [e.hasZeroSignature_iff_weight.1 h0, zero_add, componentSum_pushComponents_univ,
      weight_top_congr (hk.trans hζ.symm), hw] at h1
    exact h1.symm
  obtain ⟨v, hv, hvs⟩ := exists_isSeamShift_zpow ξ hu (y.weight ⊤)
  obtain ⟨t, ht, hts⟩ := exists_isSeamShift_wire hv p q
  obtain ⟨z, hz⟩ := Quot.exists_rep (B.hom₂ (α ≫ (p ◁ ((ξ ^ y.weight ⊤).hom ▷ q)) ≫ β))
  obtain ⟨ψ, s, hs, hsum⟩ := exists_shiftsBy_comp α β ht hy hz
  obtain ⟨φ, hφ⟩ := TwoBordism.Class.mk_eq_mk_iff.1 (show
    TwoBordism.Class.mk x.bordism = TwoBordism.Class.mk y.bordism from
      (congrArg TwoClass.bordismClass hx).trans (hxy.trans (congrArg TwoClass.bordismClass hy).symm))
  obtain ⟨r, hr⟩ := exists_shiftsBy x y φ hφ
  have h0 := weight_top_eq_add hr
  have h1 := hr.trans hs
  refine B.hom₂.injective (hx.symm.trans (Eq.trans ?_ hz))
  refine (h1.isRelated fun U _ => ?_).mk_eq_mk (weightsDetermine _ _)
  rw [eq_of_componentSum_univ (s := r + pushComponents φ.symm.continuous s) (t := 0) ?_,
    componentSum_zero]
  rw [componentSum_add, componentSum_pushComponents_univ, componentSum_zero, hsum, hts, hvs, hu1]
  omega

end Shifts

section Values

variable {k : Type w} [Field k]

section

variable {K : Type*} [Bicategory K] (F : Pseudofunctor K (FinSemisimpleLinCat.{w, v, u} k))
  {a b d : K} {r : k}

/-- The powers of a 2-cell with a scalar value have the powers of the value. -/
theorem map₂_zpow (hr : r ≠ 0) {f : a ⟶ b} (ξ : Aut f) (h : F.map₂ ξ.hom = r • 𝟙 (F.map f))
    (n : ℤ) : F.map₂ (ξ ^ n).hom = r ^ n • 𝟙 (F.map f) := by
  have hinv : F.map₂ (ξ⁻¹ : Aut f).hom = r⁻¹ • 𝟙 (F.map f) := by
    have h' : F.map₂ (ξ⁻¹ : Aut f).hom ≫ F.map₂ ξ.hom = 𝟙 _ :=
      (F.map₂_comp _ _).symm.trans ((congrArg F.map₂ ξ.inv_hom_id).trans (F.map₂_id f))
    rw [h, Linear.comp_smul, Category.comp_id] at h'
    rw [← h', inv_smul_smul₀ hr]
  induction n using Int.induction_on with
  | zero => exact (F.map₂_id f).trans (by rw [zpow_zero, one_smul])
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one₀ hr]
    change F.map₂ (ξ.hom ≫ (ξ ^ (n : ℤ)).hom) = _
    rw [F.map₂_comp, h, ih, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one₀ hr]
    change F.map₂ ((ξ⁻¹ : Aut f).hom ≫ (ξ ^ (-(n : ℤ))).hom) = _
    rw [F.map₂_comp, hinv, ih, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]

/-- A loop with a scalar value on a wire has this value. -/
theorem map₂_wire {κ : 𝟙 b ⟶ 𝟙 b} (h : F.map₂ κ = r • 𝟙 (F.map (𝟙 b))) (p : a ⟶ b)
    (q : b ⟶ d) : F.map₂ (p ◁ (κ ▷ q)) = r • 𝟙 (F.map (p ≫ 𝟙 b ≫ q)) := by
  have hr : (r • 𝟙 (F.map (𝟙 b))) ▷ F.map q = r • 𝟙 (F.map (𝟙 b) ≫ F.map q) := by
    ext X
    exact ((F.map q).functor.map_smul r _).trans (congrArg (r • ·) ((F.map q).functor.map_id _))
  have h' : F.map₂ (κ ▷ q) = r • 𝟙 (F.map (𝟙 b ≫ q)) := by
    rw [Pseudofunctor.map₂_whisker_right, h, hr, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.hom_inv_id]
  have hl : F.map p ◁ (r • 𝟙 (F.map (𝟙 b ≫ q))) = r • 𝟙 (F.map p ≫ F.map (𝟙 b ≫ q)) := by
    ext X; rfl
  rw [Pseudofunctor.map₂_whisker_left, h', hl, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.hom_inv_id]

end

variable {V : DeligneSymMonBicat.{w, v, u} k}

/-- **The value on a closed 2-cell of weight zero** over a connected manifold, from the value on
another closed 2-cell over it with a wire. -/
theorem isClosedValue_of_bordismClass_eq
    (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat) {r : k} (hr : r ≠ 0)
    {b : B.toSymMonBicat.carrier} (ξ : Aut (𝟙 b))
    (hξ : (B.hom₂ ξ.hom).bordismClass = (B.hom₂ (𝟙 (𝟙 b))).bordismClass)
    (hξZ : (linearValues Z).map₂ ξ.hom = r • 𝟙 ((linearValues Z).map (𝟙 b)))
    {ζ : TwoHom (B.hom (𝟙 b)) (B.hom (𝟙 b))} (hζ : TwoClass.mk ζ = B.hom₂ ξ.hom)
    (hw : ζ.weight ⊤ = -1) {p : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ b}
    {q : b ⟶ B.toSymMonBicat.monoidal.tensorUnit.unit}
    (α : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ p ≫ 𝟙 b ≫ q)
    (β : p ≫ 𝟙 b ≫ q ⟶ 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)
    {η : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit}
    (hη : (B.hom₂ η).HasZeroSignature)
    {x y : TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
      (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))} (hx : TwoClass.mk x = B.hom₂ η)
    [PreconnectedSpace x.bordism.carrier] (hy : TwoClass.mk y = B.hom₂ (α ≫ β))
    (hxy : (B.hom₂ η).bordismClass = (B.hom₂ (α ≫ β)).bordismClass) {z : k}
    (hz : IsClosedValue (linearValues Z) (α ≫ β) z) :
    IsClosedValue (linearValues Z) η (r ^ y.weight ⊤ * z) := by
  have hx0 : x.weight ⊤ = 0 := by
    obtain ⟨x', hx', h0⟩ := hη
    rw [weight_top_congr (hx.trans hx'.symm)]
    exact x'.hasZeroSignature_iff_weight.1 h0 ⊤
  rw [eq_comp_wire α β ξ hξ hζ hw hx hx0 hy hxy]
  intro X
  have h := map₂_wire (linearValues Z) (map₂_zpow (linearValues Z) hr ξ hξZ (y.weight ⊤)) p q
  have h' : (linearValues Z).map₂ (α ≫ (p ◁ ((ξ ^ y.weight ⊤).hom ▷ q)) ≫ β) =
      r ^ y.weight ⊤ • (linearValues Z).map₂ (α ≫ β) := by
    rw [(linearValues Z).map₂_comp, (linearValues Z).map₂_comp, h, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, ← (linearValues Z).map₂_comp]
  refine (congrArg (fun t => NatTrans.app t X) h').trans ?_
  exact (congrArg (r ^ y.weight ⊤ • ·) (hz X)).trans (smul_smul _ _ _)

end Values

end FurtherProofs.PlanarBook

end
