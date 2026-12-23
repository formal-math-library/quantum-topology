/-
Tests of the universal invariant of braids over a power series ring.
-/
import Canon.Hadic.Quasitriangular.Sanity
import Canon.Lemmas.Hadic.GroupDoubleRMatrix
import Canon.Lemmas.Links3.Braid.Row
import Canon.Published3.Braid.CompletedInvariant
import Canon.Published3.Braid.UniversalInvariant

/-!
# The universal invariant of braids over a power series ring, tested

* Words of the same braid have the same universal invariant, and the value of a product of words.
* The universal invariant of one crossing is `R`, and that of a full twist of two strands is
  `R₂₁ R`.
* For a universal R-matrix in the tensor product itself it is the universal invariant of
  `Published3.braidBeads`.
-/

noncomputable section

namespace Published3.CompletedInvariantSanity

open PowerSeries TensorProduct
open _root_.Braid (BraidGroup)

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {n : ℕ}
  {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A} {R : Hadic.completedTensor k A A}

/-! ### Values -/

/-- Value: a positive crossing has the beads of `R` on the strands that start in the places `i` and
`i + 1`. -/
theorem universalBraidInvariant_pos (hR : Hadic.IsUniversalRMatrix k Δ R) (i : Fin (n - 1)) :
    universalBraidInvariant hR [(i, true)] = adjacentLegs i R := by
  rw [universalBraidInvariant, universalBraidInvariant, map_one, one_mul, completedCrossingBeads]

private theorem permuteLegs_adjacentLegs (i : Fin (n - 1)) (x : Hadic.completedTensor k A A) :
    permuteLegs (BraidGroup.adjSwap n i) (adjacentLegs i x) =
      adjacentLegs i (Hadic.completedTensorComm k A A x) := by
  have h : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by simp [Fin.ext_iff]
  exact (permuteLegs_completedLegs_of_eq _ h h.symm (Equiv.swap_apply_left _ _)
    (Equiv.swap_apply_right _ _) x).trans (completedLegs_comm h x).symm

/-- Value: a full twist of two neighbouring strands gives the double braiding `R₂₁ R`. -/
theorem universalBraidInvariant_pos_pos (hR : Hadic.IsUniversalRMatrix k Δ R) (i : Fin (n - 1)) :
    universalBraidInvariant hR [(i, true), (i, true)] =
      adjacentLegs i (Hadic.completedTensorComm k A A R * R) := by
  rw [universalBraidInvariant, universalBraidInvariant_pos, permuteLegs_adjacentLegs, map_mul,
    completedCrossingBeads]

/-- Example: in the double `D(G)` of a finite group a full twist of two strands has the value
`∑ δ_{g h g⁻¹} g ⊗ δ_g h`. -/
theorem universalBraidInvariant_groupDouble {k : Type*} [CommRing k] {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] :
    universalBraidInvariant (n := 2) (Hadic.GroupDouble.isUniversalRMatrix k G)
        [(0, true), (0, true)] =
      ∑ g : G, ∑ h : G, Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        ![HopfAlgebra.GroupDouble.single k⟦X⟧ (g * h * g⁻¹) g,
          HopfAlgebra.GroupDouble.single k⟦X⟧ g h]) := by
  have h : Hadic.completedTensorComm k _ _ (Hadic.GroupDouble.rMatrix k G) *
      Hadic.GroupDouble.rMatrix k G = ∑ g : G, ∑ h : G, Hadic.tmul k
        (HopfAlgebra.GroupDouble.single k⟦X⟧ (g * h * g⁻¹) g)
        (HopfAlgebra.GroupDouble.single k⟦X⟧ g h) := by
    have h1 := congrArg (Hadic.toCompletion k _)
      (HopfAlgebra.GroupDouble.comm_rMatrix_mul_rMatrix (k := k⟦X⟧) (G := G))
    simp only [map_sum] at h1
    refine Eq.trans ?_ h1
    exact (map_mul (Hadic.toCompletion k _) _ _).symm
  rw [universalBraidInvariant_pos_pos, h]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  refine (completedLegs_tmul _ _ _).trans ?_
  congr 2
  ext i
  fin_cases i <;> simp

/-! ### Braids -/

/-- The element `R` in two factors, as an invertible element. -/
private theorem exists_legs (hR : Hadic.IsUniversalRMatrix k Δ R) :
    ∃ u : ∀ {i j : Fin n}, i ≠ j → (Hadic.completedPower k A n)ˣ,
      (∀ (i : Fin (n - 1)) (a b : Fin n) (h : a ≠ b), a = ⟨i, by omega⟩ → b = ⟨i + 1, by omega⟩ →
        Units.map (adjacentLegs (k := k) (A := A) i).toMonoidHom hR.isUnit.unit = u h) ∧
      (∀ (π : Equiv.Perm (Fin n)) {i j i' j' : Fin n} (h : i ≠ j) (h' : i' ≠ j'), π i = i' →
        π j = j' → permuteUnits π (u h) = u h') ∧
      (∀ {i j l m : Fin n} (hij : i ≠ j) (hlm : l ≠ m), i ≠ l → i ≠ m → j ≠ l → j ≠ m →
        Commute (u hij) (u hlm)) ∧
      ∀ {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
        u hij * u hil * u hjl = u hjl * u hil * u hij :=
  ⟨fun h => Units.map (completedLegs h).toMonoidHom hR.isUnit.unit, by rintro i _ _ _ rfl rfl; rfl,
    fun π _ _ _ _ h h' hi hj => Units.ext (permuteLegs_completedLegs_of_eq π h h' hi hj R),
    fun hij hlm hil him hjl hjm => Units.ext (commute_completedLegs hij hlm hil him hjl hjm R R),
    fun hij hil hjl => Units.ext
      (completedLegs_yangBaxter (Hadic.yangBaxter_of_isUniversalRMatrix k hR) hij hil hjl)⟩

/-- The inverses of the beads and the transpositions satisfy the relations of the braid group. -/
private theorem exists_hom (hR : Hadic.IsUniversalRMatrix k Δ R) (n : ℕ) :
    ∃ φ : BraidGroup n →* (Hadic.completedPower k A n)ˣ ⋊[permuteUnits] Equiv.Perm (Fin n),
      ∀ i, φ (BraidGroup.σ i) = ⟨(Units.map (adjacentLegs i).toMonoidHom hR.isUnit.unit)⁻¹,
        BraidGroup.adjSwap n i⟩ := by
  obtain ⟨u, hu, hπ, hc, hb⟩ := exists_legs (n := n) hR
  have hs (i : Fin (n - 1)) : BraidGroup.adjSwap n i =
    Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := rfl
  refine ⟨BraidGroup.lift (fun i => ⟨(Units.map (adjacentLegs i).toMonoidHom hR.isUnit.unit)⁻¹,
    BraidGroup.adjSwap n i⟩) (fun i j h => ?_) fun i j h => ?_, fun i => BraidGroup.lift_σ _ _ _ i⟩
  · have hn := j.2
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, by omega⟩
    let c : Fin n := ⟨j, by omega⟩
    let d : Fin n := ⟨j + 1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]
    have hac : a ≠ c := by simp [a, c, Fin.ext_iff]; omega
    have had : a ≠ d := by simp [a, d, Fin.ext_iff]; omega
    have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]; omega
    have hbd : b ≠ d := by simp [b, d, Fin.ext_iff]; omega
    refine SemidirectProduct.ext ?_ (BraidGroup.adjSwap_comm n i j h)
    simp only [SemidirectProduct.mul_left, map_inv, hu i a b hab rfl rfl, hu j c d hcd rfl rfl]
    rw [hs i, hs j, hπ _ hcd hcd (Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm)
        (Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm),
      hπ _ hab hab (Equiv.swap_apply_of_ne_of_ne hac had) (Equiv.swap_apply_of_ne_of_ne hbc hbd)]
    exact (hc hab hcd hac had hbc hbd).inv_inv.eq
  · have hn := j.2
    obtain ⟨a, ha⟩ : ∃ a : Fin n, a = ⟨i, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨b, hb1⟩ : ∃ b : Fin n, b = ⟨i + 1, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨c, hc1⟩ : ∃ c : Fin n, c = ⟨j + 1, by omega⟩ := ⟨_, rfl⟩
    have hb2 : b = ⟨j, by omega⟩ := hb1.trans (Fin.ext h)
    have hab : a ≠ b := by simp [ha, hb1, Fin.ext_iff]
    have hbc : b ≠ c := by simp [hb2, hc1, Fin.ext_iff]
    have hac : a ≠ c := by simp [ha, hc1, Fin.ext_iff]; omega
    have h1 : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
    have h2 : Equiv.swap b c a = a := Equiv.swap_apply_of_ne_of_ne hab hac
    have hsi : BraidGroup.adjSwap n i = Equiv.swap a b := by rw [ha, hb1]; rfl
    have hsj : BraidGroup.adjSwap n j = Equiv.swap b c := by rw [hb2, hc1]; rfl
    refine SemidirectProduct.ext ?_ (BraidGroup.adjSwap_braid n i j h)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_inv, map_mul,
      MulAut.mul_apply, hu i a b hab ha hb1, hu j b c hbc hb2 hc1, hsi, hsj,
      hπ _ hbc hac (Equiv.swap_apply_right a b) h1, hπ _ hab hac h2 (Equiv.swap_apply_left b c),
      hπ _ hac hbc (Equiv.swap_apply_left a b) h1, hπ _ hac hab h2 (Equiv.swap_apply_right b c),
      ← mul_inv_rev, ← mul_assoc]
    exact congrArg (·⁻¹) (hb hab hac hbc).symm

/-- Property: the universal invariant of a word is the inverse of the first component of the
homomorphism. -/
private theorem mul_left_eq_one (hR : Hadic.IsUniversalRMatrix k Δ R)
    {φ : BraidGroup n →* (Hadic.completedPower k A n)ˣ ⋊[permuteUnits] Equiv.Perm (Fin n)}
    (hφ : ∀ i, φ (BraidGroup.σ i) = ⟨(Units.map (adjacentLegs i).toMonoidHom hR.isUnit.unit)⁻¹,
        BraidGroup.adjSwap n i⟩) (w : Braid.Word n) :
    universalBraidInvariant hR w * (φ (BraidGroup.mk n (FreeGroup.mk w))).left = 1 := by
  induction w with
  | nil => simp [universalBraidInvariant, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    have h1 : φ (BraidGroup.mk n (FreeGroup.mk (a :: w))) =
        φ (BraidGroup.mk n (FreeGroup.mk [a])) * φ (BraidGroup.mk n (FreeGroup.mk w)) := by
      rw [← map_mul, ← map_mul]
      rfl
    have h2 : completedCrossingBeads hR a * (φ (BraidGroup.mk n (FreeGroup.mk [a]))).left = 1 ∧
        (φ (BraidGroup.mk n (FreeGroup.mk [a]))).right = BraidGroup.adjSwap n a.1 := by
      obtain ⟨i, _ | _⟩ := a
      · have h3 : φ (BraidGroup.mk n (FreeGroup.mk [(i, false)])) = (φ (BraidGroup.σ i))⁻¹ := by
          rw [← map_inv]
          rfl
        have h4 : (BraidGroup.adjSwap n i)⁻¹ = BraidGroup.adjSwap n i := Equiv.swap_inv _ _
        rw [h3, hφ, SemidirectProduct.inv_left, SemidirectProduct.inv_right, h4, inv_inv,
          coe_permuteUnits]
        refine ⟨?_, rfl⟩
        have h5 : permuteLegs (BraidGroup.adjSwap n i) (Units.map (adjacentLegs i).toMonoidHom
            hR.isUnit.unit : Hadic.completedPower k A n) =
              adjacentLegs i (Hadic.completedTensorComm k A A R) := permuteLegs_adjacentLegs i R
        rw [h5, completedCrossingBeads, ← map_mul, ← map_mul]
        have h6 : (↑hR.isUnit.unit⁻¹ : Hadic.completedTensor k A A) * R = 1 :=
          hR.isUnit.unit.inv_mul
        rw [h6, map_one, map_one]
      · have h3 : φ (BraidGroup.mk n (FreeGroup.mk [(i, true)])) = _ := hφ i
        rw [h3]
        exact ⟨Units.mul_inv (Units.map (adjacentLegs i).toMonoidHom hR.isUnit.unit), rfl⟩
    rw [h1, SemidirectProduct.mul_left, h2.2, Units.val_mul, coe_permuteUnits,
      universalBraidInvariant, mul_assoc, ← mul_assoc (completedCrossingBeads hR a), h2.1, one_mul,
      ← map_mul, ih, map_one]

/-- Property: words of the same braid have the same universal invariant. -/
theorem universalBraidInvariant_eq (hR : Hadic.IsUniversalRMatrix k Δ R) {w w' : Braid.Word n}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    universalBraidInvariant hR w = universalBraidInvariant hR w' := by
  obtain ⟨φ, hφ⟩ := exists_hom hR n
  have h1 := mul_left_eq_one hR hφ w
  have h2 := mul_left_eq_one hR hφ w'
  rw [← h] at h2
  exact (Units.mul_left_inj _).1 (h1.trans h2.symm)

/-- Property: the value of a product of braids. The strands of the second braid start where those of
the first one end. -/
theorem universalBraidInvariant_append (hR : Hadic.IsUniversalRMatrix k Δ R) (w w' : Braid.Word n) :
    universalBraidInvariant hR (w ++ w') =
      permuteLegs (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))
        (universalBraidInvariant hR w') * universalBraidInvariant hR w := by
  induction w with
  | nil => simp [universalBraidInvariant, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    rw [List.cons_append, universalBraidInvariant, ih, universalBraidInvariant,
      BraidGroup.toPerm_mk_cons, map_mul, map_mul, mul_assoc]
    rfl

/-! ### The tensor product itself -/

private theorem permuteFactors_eq (π : Equiv.Perm (Fin n)) (x : ⨂[k⟦X⟧] _ : Fin n, A) :
    permuteFactors π x = PiTensorProduct.reindex k⟦X⟧ (fun _ => A) π x := by
  refine LinearMap.congr_fun (f := (permuteFactors π).toLinearMap)
    (g := (PiTensorProduct.reindex k⟦X⟧ (fun _ => A) π).toLinearMap)
    (PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)) x
  exact (permuteFactors_tprod π y).trans
    (PiTensorProduct.reindex_tprod (R := k⟦X⟧) (s := fun _ => A) π y).symm

private theorem completedLegs_toCompletion {i j : Fin n} (h : i ≠ j) (x : A ⊗[k⟦X⟧] A) :
    completedLegs h (Hadic.toCompletion k _ x) = Hadic.toCompletion k _ (twoLegs i j x) := by
  rw [completedLegs, Hadic.completionMap_toCompletion]
  congr 1
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => exact Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- Link: for a universal R-matrix in the tensor product itself it is the universal invariant in the
tensor power. -/
theorem universalBraidInvariant_toCompletion {R : (A ⊗[k⟦X⟧] A)ˣ}
    (hR : Hadic.IsUniversalRMatrix k Δ (Hadic.toCompletion k (A ⊗[k⟦X⟧] A) ↑R))
    (w : Braid.Word n) :
    universalBraidInvariant hR w = Hadic.toCompletion k _ (braidBeads R w) := by
  have h : hR.isUnit.unit = Units.map (Hadic.toCompletion k (A ⊗[k⟦X⟧] A)).toMonoidHom R :=
    Units.ext rfl
  induction w with
  | nil => exact (map_one (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, A))).symm
  | cons a w ih =>
    rw [universalBraidInvariant, braidBeads, ih, permuteLegs_toCompletion, map_mul,
      permuteFactors_eq]
    congr 1
    obtain ⟨i, _ | _⟩ := a
    · rw [completedCrossingBeads, h, ← map_inv]
      exact (completedLegs_comm _ _).trans (completedLegs_toCompletion _ _)
    · exact completedLegs_toCompletion _ _

end Published3.CompletedInvariantSanity

end
