/-
Tests of the linking parameters of a datum of finite Cartan type.
-/
import Canon.Published3.Hopf.CartanTypeDatum.Sanity
import Canon.Published3.Hopf.LinkingParameters
import Canon.Lemmas.Links3.Hopf.LinkedDatum
import Canon.Lemmas.Links3.Hopf.SingleLink
import Canon.RingTheory.HopfAlgebra.Pointed.Lifting

/-!
# Tests of linking parameters

Two linked vertices satisfy `χⱼ(gⱼ) = χᵢ(gᵢ)⁻¹`, and a vertex is linked to at most one other if the
order of `χᵢ(gᵢ)` is infinite.  There are no parameters for one half of a quantum group, and an
arbitrary one for the two halves of the quantum group of `sl₂`.
-/

namespace Published3.LinkingParametersSanity

open _root_.QuantumGroup CartanDatum Links.CartanType

variable {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I] [LinearOrder I] {C : CartanDatum I}
  {D : CartanTypeDatum k Γ C}

/-- If `xᵢ` and `xⱼ` are linked, then `χᵢ(gⱼ) χⱼ(gᵢ) = 1` and `χⱼ(gⱼ) = χᵢ(gᵢ)⁻¹`. -/
theorem braiding_of_scalar_ne_zero (l : D.LinkingParameters) {i j : I} (h : l.scalar i j ≠ 0) :
    D.braiding i j * D.braiding j i = 1 ∧ D.braiding j j = (D.braiding i i)⁻¹ := by
  have h1 : C.cartan i j = 0 :=
    cartan_eq_zero_of_component_ne fun h' => h (l.eq_zero_of_component_eq i j h')
  have h2 : D.χ i * D.χ j = 1 := by_contra fun h' => h (l.eq_zero_of_χ_mul_ne_one i j h')
  have h3 : D.braiding i j * D.braiding j i = 1 := by rw [D.cartan i j, h1, zpow_zero]
  have h4 : D.braiding i i * D.braiding i j = 1 := DFunLike.congr_fun h2 (D.g i)
  have h5 : D.braiding j i * D.braiding j j = 1 := DFunLike.congr_fun h2 (D.g j)
  refine ⟨h3, ?_⟩
  rw [eq_inv_of_mul_eq_one_right h5, ← eq_inv_of_mul_eq_one_left h3,
    eq_inv_of_mul_eq_one_right h4]

/-- A vertex with `χᵢ(gᵢ)` of infinite order is linked to at most one other vertex. -/
theorem eq_of_scalar_ne_zero (l : D.LinkingParameters) {i j m : I}
    (hi : ¬ IsOfFinOrder (D.braiding i i)) (hj : l.scalar i j ≠ 0) (hm : l.scalar i m ≠ 0) :
    j = m := by
  by_contra hjm
  have h1 : D.χ j = D.χ m := mul_left_cancel (a := D.χ i)
    ((by_contra fun h => hj (l.eq_zero_of_χ_mul_ne_one i j h) : D.χ i * D.χ j = 1).trans
      (by_contra fun h => hm (l.eq_zero_of_χ_mul_ne_one i m h) : D.χ i * D.χ m = 1).symm)
  have h2 := (braiding_of_scalar_ne_zero l hj).2
  have h3 := (braiding_of_scalar_ne_zero l hm).2
  have h4 : D.braiding j m = D.braiding j j := DFunLike.congr_fun h1.symm (D.g j)
  have h5 : D.braiding m j = D.braiding m m := DFunLike.congr_fun h1 (D.g m)
  have h6 := D.cartan j m
  rw [h4, h5, h2, h3, ← zpow_two, inv_zpow', inv_zpow'] at h6
  have h7 := injective_zpow_iff_not_isOfFinOrder.2 hi h6
  have h8 := C.cartan_nonpos j m hjm
  omega

/-- The parameter of two vertices `i < j` that can be linked is arbitrary. -/
theorem exists_scalar_eq {i j : I} (hij : i < j) (hc : C.component i ≠ C.component j)
    (hg : D.g i * D.g j ≠ 1) (hχ : D.χ i * D.χ j = 1) (c : k) :
    ∃ l : D.LinkingParameters, l.scalar i j = c :=
  ⟨Links.singleLink hij hc hg hχ c, Links.singleLink_scalar hij hc hg hχ c⟩

omit [Field k] [CommGroup Γ] [Fintype I] [LinearOrder I] in
/-- Two vertices lie in the same component if a path joins them. -/
theorem component_eq_iff {i j : I} : C.component i = C.component j ↔
    (SimpleGraph.fromRel fun i j => C.cartan i j ≠ 0).Reachable i j := by
  constructor
  · intro h
    replace h := Quot.eqvGen_exact h
    induction h with
    | rel a b h =>
      by_cases hab : a = b
      · exact hab ▸ .rfl
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, .inl h⟩)
    | refl => exact .rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih =>
      refine .trans ?_ ih
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
      exacts [component_eq_of_cartan_ne_zero h, (component_eq_of_cartan_ne_zero h).symm]

/-- For the vertices `0, …, θ - 1` these are the linking data of the library. -/
theorem exists_linkingDatum_iff {θ : ℕ} {C : CartanDatum (Fin θ)} (D : CartanTypeDatum k Γ C)
    (R : C.cartan.CartanRealization Γ k) (hg : R.g = D.g) (hχ : R.χ = D.χ) (s : Fin θ → Fin θ → k) :
    (∃ l : D.LinkingParameters, l.scalar = s) ↔ ∃ L : R.LinkingDatum, L.scalar = s := by
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨⟨l.scalar, fun i j h => ?_⟩, rfl⟩
    by_contra h0
    refine h ⟨lt_of_not_ge fun h' => h0 (l.eq_zero_of_le i j h'), fun h' => h0 ?_, ?_, ?_⟩
    · exact l.eq_zero_of_component_eq i j (component_eq_iff.2 h')
    · exact hg ▸ fun h' => h0 (l.eq_zero_of_g_mul_eq_one i j h')
    · exact hχ ▸ by_contra fun h' => h0 (l.eq_zero_of_χ_mul_ne_one i j h')
  · rintro ⟨L, rfl⟩
    refine ⟨⟨L.scalar, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩, rfl⟩ <;>
      refine L.scalar_eq_zero i j fun h' => ?_
    · exact h.not_gt h'.1
    · exact h'.2.1 (component_eq_iff.1 h)
    · exact h'.2.2.1 (hg ▸ h)
    · exact h (hχ ▸ h'.2.2.2)

/-- Comparison. The linking parameters are those of `FurtherTheorems.PointedHopf`. -/
theorem exists_scalar_eq_iff {θ : ℕ} (D : FurtherTheorems.PointedHopf.FiniteCartanDatum θ Γ k)
    (s : Fin θ → Fin θ → k) :
    (∃ l : (CartanTypeDatumSanity.ofFinite D).LinkingParameters, l.scalar = s) ↔
      ∃ l : D.LinkingParameters, l.scalar = s := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨⟨l.scalar, fun i j h => ⟨lt_of_not_ge fun h' => h (l.eq_zero_of_le i j h'),
      fun h' => h (l.eq_zero_of_component_eq i j h'),
      fun h' => h (l.eq_zero_of_g_mul_eq_one i j h'),
      by_contra fun h' => h (l.eq_zero_of_χ_mul_ne_one i j h')⟩⟩, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨⟨l.scalar, fun i j h => by_contra fun h' => h.not_gt (l.of_ne_zero i j h').1,
      fun i j h => by_contra fun h' => (l.of_ne_zero i j h').2.1 h,
      fun i j h => by_contra fun h' => (l.of_ne_zero i j h').2.2.1 h,
      fun i j h => by_contra fun h' => h (l.of_ne_zero i j h').2.2.2⟩, rfl⟩

/-- There are no linking parameters for one half of a quantum group. -/
theorem scalar_quantumGroupDatum (hC : C.IsFiniteType) (v : kˣ) (hv : ∀ i, v ^ C.pairing i i ≠ 1)
    (l : (quantumGroupDatum hC v hv).LinkingParameters) : l.scalar = 0 := by
  ext i j
  by_contra h
  have h1 : C.cartan i j = 0 :=
    cartan_eq_zero_of_component_ne fun h' => h (l.eq_zero_of_component_eq i j h')
  have h2 : (quantumGroupDatum hC v hv).braiding i i *
      (quantumGroupDatum hC v hv).braiding i j = 1 :=
    DFunLike.congr_fun (by_contra fun h' => h (l.eq_zero_of_χ_mul_ne_one i j h') :
      (quantumGroupDatum hC v hv).χ i * (quantumGroupDatum hC v hv).χ j = 1) _
  rw [quantumGroupDatum, braiding_ofBraiding] at h2
  exact hv i (by simpa [CartanDatum.pairing, h1] using h2)

/-- In particular there are none for the datum of type `A₁ × A₁` with `χᵢ(gᵢ) = 4`. -/
theorem scalar_rationalDatum (l : (rationalDatum isFiniteType_typeA1A1).LinkingParameters) :
    l.scalar 0 1 = 0 :=
  congrFun₂ (scalar_quantumGroupDatum _ _ _ l) 0 1

/-- The two halves of the quantum group of `sl₂` can be linked. -/
theorem exists_slTwo : ∃ l : rationalSlTwoDatum.LinkingParameters, l.scalar 0 1 = 1 :=
  exists_scalar_eq zero_lt_one typeA1A1_component_zero_ne_one (by decide) (mul_inv_cancel _) 1

/-- The parameter belongs to the pair `0 < 1`, not to the pair `1, 0`. -/
theorem scalar_one_zero (l : rationalSlTwoDatum.LinkingParameters) : l.scalar 1 0 = 0 :=
  l.eq_zero_of_le 1 0 zero_le_one

/-- The two ends of the Dynkin diagram of type `A₃` cannot be linked. -/
theorem scalar_typeA3 (D : CartanTypeDatum ℚ (Multiplicative (Fin 3 → ℤ)) (typeA 3))
    (l : D.LinkingParameters) : l.scalar 0 2 = 0 :=
  l.eq_zero_of_component_eq 0 2 <|
    (component_eq_of_cartan_ne_zero (i := 0) (j := 1) (by decide)).trans
      (component_eq_of_cartan_ne_zero (by decide))

/-- No vertices can be linked over the group with two elements, since `gᵢ gⱼ = 1`. -/
theorem scalar_zmodTwo (D : CartanTypeDatum ℚ (Multiplicative (ZMod 2)) typeA1A1)
    (l : D.LinkingParameters) : l.scalar 0 1 = 0 := by
  have h : ∀ i, D.g i ≠ 1 := fun i h => D.ne_one i (by rw [h, map_one])
  have h2 : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
  exact l.eq_zero_of_g_mul_eq_one 0 1 (h2 _ _ (h 0) (h 1))

end Published3.LinkingParametersSanity
