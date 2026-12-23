import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Basic.Sanity
import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Explicit

/-!
# Tests for the explicit form of a strict 2-representation

The structure `TwoRepresentationData` is tested on the models of
`Representation/Basic/Sanity.lean`.

* `subsetRep`: the data `subsetData` of `sl₂`, modelled on the fixed points of the Grassmannians
  of a plane, with non-zero dot and crossing.
* The same data with the crossing replaced by zero underlie no such structure.
* The two-colour data `naturalData c` of `sl₃` underlie one exactly when `c 0 = 2 * c 1`.
* The relations are a property: the structure is determined by its generating data, and
  generating data underlie a structure exactly when they satisfy the relations.
* The 2-arrows are data: two different structures have the same objects and 1-arrows.
* In every such structure the crossing of a colour with itself squares to zero.
* For equal colours `σ_{ss}` need not be invertible: it is not in `subsetRep` at the weight `2`.
* The invertibility of `ρ` is a requirement of its own.  In the data `zeroData` of
  `Representation/Basic/Sanity.lean` every `E_s` and `F_s` is zero, so the relations hold and
  `σ` is invertible for free, and these data underlie a structure exactly when every `ρ_{s,λ}`
  is invertible, that is when the support is orthogonal to the simple coroots.  For `sl₂` the
  support `{0}` gives the trivial 2-representation and the support `{0, 1}` gives none.
* In every structure a weight not orthogonal to `α_s^∨` at which `F_s E_s` and `E_s F_s` are
  zero carries the zero category.
-/

namespace TwoKacMoody

namespace ExplicitSanity

open CategoryTheory Bicategory Limits RepresentationSanity SubsetModel WeightSupport

/-- The 2-representation of `sl₂` on the families indexed by the subsets of a two-element set. -/
noncomputable def subsetRep : TwoRepresentationData rootDatumSl2 qMatrixSl2 (FamB ℚ) where
  toGeneratingData := subsetData
  isTwoRepresentation := isTwoRepresentation_subsetData

/-- The dot of `subsetRep` on `E` from weight `0` to weight `2` is not zero. -/
theorem x_subsetRep_ne_zero :
    subsetRep.x () (rfl : (0 : ℤ) + rootDatumSl2.simpleRoot () = 2) ≠ 0 :=
  x_subsetData_ne_zero

/-- The crossing of `subsetRep` on `E E` from weight `-2` to weight `2` is not zero. -/
theorem tau_subsetRep_ne_zero :
    subsetRep.tau () () (μ := -2) (ν₁ := 0) (ν₂ := 0) (ρ := 2) rfl rfl rfl rfl ≠ 0 :=
  tau_subsetData_ne_zero

/-- For equal colours `σ_{ss}` need not be invertible, which is why the second requirement
concerns `s ≠ t` only: in `subsetRep` at the weight `2` it goes from `E F`, whose identity is
not zero, to `F E`, which passes through the weight `4` and is a zero 1-arrow. -/
theorem not_isIso_sigma_self_subsetRep :
    ¬ IsIso (subsetRep.sigma () () (rfl : (0 : ℤ) + rootDatumSl2.simpleRoot () = _) rfl rfl
      rfl) := by
  intro h
  have e4 : IsEmpty (Idx 4) := ⟨fun p => absurd p.2 (by revert p; decide)⟩
  have hz := IsZero.of_iso (isZero_spreadHom_comp (k := ℚ) 2 4 2) (@asIso _ _ _ _ _ h)
  exact id_spreadHom_comp_ne_zero (k := ℚ) (a := 2) (b := 0) (c := 2) ⟨(true, true), by decide⟩
    ⟨(true, false), by decide⟩ ⟨(true, true), by decide⟩ (hz.eq_of_src _ _)

/-- There is a 2-representation in which some `σ_{ss}` is not invertible. -/
theorem exists_not_isIso_sigma_self :
    ∃ (I X Y : Type) (_ : AddCommGroup X) (_ : AddCommGroup Y) (C : Matrix I I ℤ)
      (D : C.RootDatum X Y) (Q : ParameterMatrix C ℚ) (B : Type) (_ : Bicategory.{1, 1} B)
      (_ : ∀ a b : B, Preadditive (a ⟶ b)) (_ : ∀ a b : B, Linear ℚ (a ⟶ b))
      (V : TwoRepresentationData D Q B) (s : I) (μ : X),
      ¬ IsIso (V.sigma s s (rfl : μ + D.simpleRoot s = _) rfl rfl rfl) :=
  ⟨_, _, _, _, _, _, rootDatumSl2, qMatrixSl2, FamB ℚ, _, _, _, subsetRep, (), 0,
    not_isIso_sigma_self_subsetRep⟩

/-- The data `subsetData` without their crossing underlie no 2-representation. -/
theorem not_exists_toGeneratingData_eq_subsetDataZeroTau :
    ¬ ∃ V : TwoRepresentationData rootDatumSl2 qMatrixSl2 (FamB ℚ),
      V.toGeneratingData = subsetDataZeroTau := fun ⟨V, hV⟩ =>
  not_isTwoRepresentation_subsetDataZeroTau (hV ▸ V.isTwoRepresentation)

/-- The two-colour data of `sl₃` with dots `c 0` and `c 1` underlie a 2-representation exactly
when `c 0 = 2 * c 1`. -/
theorem exists_toGeneratingData_eq_naturalData_iff (c : Fin 2 → ℤ) :
    (∃ V : TwoRepresentationData rootDatumSl3 qMatrixSl3 (FamB ℚ),
      V.toGeneratingData = naturalData c) ↔ c 0 = 2 * c 1 :=
  ⟨fun ⟨V, hV⟩ => eq_of_isTwoRepresentation_naturalData (hV ▸ V.isTwoRepresentation),
    fun hc => ⟨⟨naturalData c, isTwoRepresentation_naturalData hc⟩, rfl⟩⟩

section General

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  {D : C.RootDatum X Y} {k : Type*} [CommRing k] {Q : ParameterMatrix C k}
  {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- The relations are a property: a structure is determined by its generating data. -/
theorem toGeneratingData_injective :
    Function.Injective (TwoRepresentationData.toGeneratingData (D := D) (Q := Q) (B := B)) := by
  rintro ⟨V, hV⟩ ⟨W, hW⟩ (rfl : V = W)
  rfl

/-- Generating data underlie a structure exactly when they satisfy the relations and the two
invertibility conditions. -/
theorem exists_toGeneratingData_eq_iff (G : GeneratingData D B) :
    (∃ V : TwoRepresentationData D Q B, V.toGeneratingData = G) ↔ G.IsTwoRepresentation Q :=
  ⟨fun ⟨V, hV⟩ => hV ▸ V.isTwoRepresentation, fun h => ⟨⟨G, h⟩, rfl⟩⟩

/-- In every 2-representation the crossing of a colour with itself squares to zero. -/
theorem tau_comp_tau_self_eq_zero (V : TwoRepresentationData D Q B) (s : I) {μ ν₁ ν₂ ρ : X}
    (h₁ : μ + D.simpleRoot s = ν₁) (h₂ : ν₁ + D.simpleRoot s = ρ)
    (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot s = ρ) :
    V.tau s s h₃ h₄ h₁ h₂ ≫ V.tau s s h₁ h₂ h₃ h₄ = 0 :=
  tau_comp_tau_self V.isTwoRepresentation s h₁ h₂ h₃ h₄

/-- The invertibility of `ρ_{s,λ}` has content in every 2-representation: at a weight `λ` not
orthogonal to `α_s^∨` at which `F_s E_s` and `E_s F_s` are zero objects, the identity 1-arrow
of `V_λ` is a zero object.  This is the categorical form of the fact that a weight vector killed
by `e_s` and `f_s` has a weight orthogonal to `α_s^∨`. -/
theorem isZero_id_of_isZero_comp (V : TwoRepresentationData D Q B) (s : I) (l : X)
    (hFE : IsZero (V.f s (sub_add_cancel l (D.simpleRoot s)) ≫ V.e s (sub_add_cancel l _)))
    (hEF : IsZero (V.e s (rfl : l + D.simpleRoot s = _) ≫ V.f s rfl))
    (hl : D.pairing (D.simpleCoroot s) l ≠ 0) : IsZero (𝟙 (V.obj l)) := by
  have := V.isTwoRepresentation.isIso_rho s l
  rcases lt_or_gt_of_ne hl with hneg | hpos
  · have hi : 0 < (-(D.pairing (D.simpleCoroot s) l)).toNat := by omega
    refine isZero_of_isIso_mat (V.rho s l) ?_ (some ⟨0, hi⟩)
    rintro (_ | j)
    · exact hEF
    · exact absurd j.2 (by omega)
  · have hi : 0 < (D.pairing (D.simpleCoroot s) l).toNat := by omega
    refine isZero_of_isIso_mat (inv (V.rho s l)) ?_ (some ⟨0, hi⟩)
    rintro (_ | j)
    · exact hFE
    · exact absurd j.2 (by omega)

end General

section ZeroData

variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  {D : C.RootDatum X Y} {k : Type} [CommRing k] {S : Set X}

/-- In the zero data every 1-arrow `E_s E_t`, `F_t E_s` and `E_s F_t` is a zero object, so the
four relations hold and every `σ_{st}` is invertible.  Hence the zero data underlie a
2-representation exactly when every `ρ_{s,λ}` is invertible: this is a requirement of its
own. -/
theorem exists_toGeneratingData_eq_zeroData_iff_isIso_rho (Q : ParameterMatrix C k) :
    (∃ V : TwoRepresentationData D Q (ModB k S), V.toGeneratingData = zeroData D k S) ↔
      ∀ s l, IsIso ((zeroData D k S).rho s l) := by
  refine ⟨fun ⟨V, hV⟩ s l => (hV ▸ V.isTwoRepresentation).isIso_rho s l,
    fun h => ⟨⟨zeroData D k S, ?_⟩, rfl⟩⟩
  exact
    { quadratic := fun _ _ {_ _ _ _} _ _ _ _ => (isZero_comp_zeroHom _).eq_of_src _ _
      braid := fun _ _ _ _ _ => (isZero_of_forall _ fun _ => isZero_pt _).eq_of_src _ _
      braid_self := fun _ _ _ => (isZero_of_forall _ fun _ => isZero_pt _).eq_of_src _ _
      dot_left := fun _ _ {_ _ _ _} _ _ _ _ => (isZero_comp_zeroHom _).eq_of_src _ _
      dot_right := fun _ _ {_ _ _ _} _ _ _ _ => (isZero_comp_zeroHom _).eq_of_src _ _
      isIso_rho := h
      isIso_sigma := fun _ _ _ {_ _ _ _} _ _ _ _ =>
        isIso_of_isZero _ (isZero_comp_zeroHom _) (isZero_comp_zeroHom _) }

/-- Over a non-zero ring the zero data underlie a 2-representation exactly when every weight of
the support is orthogonal to all simple coroots. -/
theorem exists_toGeneratingData_eq_zeroData_iff [Nontrivial k] (Q : ParameterMatrix C k) :
    (∃ V : TwoRepresentationData D Q (ModB k S), V.toGeneratingData = zeroData D k S) ↔
      ∀ l ∈ S, ∀ s, D.pairing (D.simpleCoroot s) l = 0 :=
  (exists_toGeneratingData_eq_iff _).trans (isTwoRepresentation_zeroData_iff Q)

/-- The trivial 2-representation of `sl₂`: all rational vector spaces in weight `0`, nothing in
the other weights, and `E = F = 0`. -/
theorem exists_toGeneratingData_eq_zeroData_sl2 :
    ∃ V : TwoRepresentationData rootDatumSl2 qMatrixSl2 (ModB ℚ {0}),
      V.toGeneratingData = zeroData rootDatumSl2 ℚ {0} :=
  ⟨⟨_, isTwoRepresentation_zeroData_sl2⟩, rfl⟩

/-- The 2-arrow `ρ_{s,1}` of the zero data of `sl₂` supported on the weights `0` and `1` is not
invertible: it goes from the zero 1-arrow `F E` to the sum of the zero 1-arrow `E F` and the
identity 1-arrow of the category of all rational vector spaces. -/
theorem not_isIso_rho_zeroData_sl2 : ¬ IsIso ((zeroData rootDatumSl2 ℚ {0, 1}).rho () 1) := by
  intro h
  have hi : 0 < (rootDatumSl2.pairing (rootDatumSl2.simpleCoroot ()) 1).toNat := by decide
  refine not_isZero_id_of_mem (k := ℚ) (S := {0, 1}) (l := (1 : ℤ)) (Set.mem_insert_of_mem _ rfl)
    (isZero_of_isIso_mat (inv ((zeroData rootDatumSl2 ℚ {0, 1}).rho () 1)) ?_ (some ⟨0, hi⟩))
  rintro (_ | j)
  · exact isZero_comp_zeroHom _
  · exact (Fin.cast (by decide :
      (-(rootDatumSl2.pairing (rootDatumSl2.simpleCoroot ()) 1)).toNat = 0) j).elim0

/-- The zero data of `sl₂` supported on the weights `0` and `1` satisfy the four relations and
have every `σ` invertible, but `ρ_{s,1}` is not invertible: they underlie no 2-representation. -/
theorem not_exists_toGeneratingData_eq_zeroData_sl2 :
    ¬ ∃ V : TwoRepresentationData rootDatumSl2 qMatrixSl2 (ModB ℚ {0, 1}),
      V.toGeneratingData = zeroData rootDatumSl2 ℚ {0, 1} := fun h =>
  not_isIso_rho_zeroData_sl2
    ((exists_toGeneratingData_eq_zeroData_iff_isIso_rho qMatrixSl2).mp h () 1)

end ZeroData

/-- Two multiplications by constants on a non-zero 1-arrow agree only for equal constants. -/
theorem eq_of_scale_const_eq {a b : ℤ} (i : Idx a) (j : Idx b) {m n : ℤ}
    (h : scale (k := ℚ) a b (fun _ _ => m) = scale a b fun _ _ => n) : m = n := by
  have h1 : scaleMap (k := ℚ) (P := fun _ : Idx a => ℚ) (fun _ => m) (fun _ => 1) i =
      scaleMap (k := ℚ) (P := fun _ : Idx a => ℚ) (fun _ => n) (fun _ => 1) i :=
    congrArg (fun v : Idx a → ℚ => v i)
      (LinearMap.congr_fun (congrArg (fun η => app η (unitFam a) j) h) _)
  have h2 : (m : ℚ) = n := (zsmul_one _).symm.trans (h1.trans (zsmul_one _))
  exact_mod_cast h2

/-- The 2-arrows are part of the data: there are a root datum, parameters and a linear bicategory
with two different 2-representations on the same objects and 1-arrows.  The witnesses are the
2-representations of `sl₃` on `naturalData ![0, 0]` and on `naturalData ![2, 1]`. -/
theorem exists_ne_of_toActionData_eq :
    ∃ (I X Y : Type) (_ : AddCommGroup X) (_ : AddCommGroup Y) (C : Matrix I I ℤ)
      (D : C.RootDatum X Y) (Q : ParameterMatrix C ℚ) (B : Type) (_ : Bicategory.{1, 1} B)
      (_ : ∀ a b : B, Preadditive (a ⟶ b)) (_ : ∀ a b : B, Linear ℚ (a ⟶ b))
      (V W : TwoRepresentationData D Q B), V.toActionData = W.toActionData ∧ V ≠ W := by
  refine ⟨_, _, _, _, _, _, rootDatumSl3, qMatrixSl3, FamB ℚ, _, _, _,
    ⟨naturalData ![0, 0], isTwoRepresentation_naturalData rfl⟩,
    ⟨naturalData ![2, 1], isTwoRepresentation_naturalData rfl⟩, rfl, fun h => ?_⟩
  have hG : naturalData ![0, 0] = naturalData ![2, 1] :=
    congrArg TwoRepresentationData.toGeneratingData h
  have hx : HEq ((naturalData ![0, 0]).x 0 (rfl : ![-1, 1] + rootDatumSl3.simpleRoot 0 = _))
      ((naturalData ![2, 1]).x 0 (rfl : ![-1, 1] + rootDatumSl3.simpleRoot 0 = _)) := by
    rw [hG]
  have hx' : scale (k := ℚ) (slotSl3 ![-1, 1]) (slotSl3 (![-1, 1] + rootDatumSl3.simpleRoot 0))
      (fun _ _ => (0 : ℤ)) = scale _ _ fun _ _ => (2 : ℤ) := eq_of_heq hx
  exact absurd (eq_of_scale_const_eq ⟨(true, true), by decide⟩ ⟨(true, true), by decide⟩ hx')
    (by decide)

end ExplicitSanity

end TwoKacMoody
