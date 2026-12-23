/-
Values and properties of the hard Lefschetz property.
-/
import Canon.Published3.LinearAlgebra.HardLefschetz
import Canon.Published3.Soergel.Lefschetz
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Hard Lefschetz: values and properties

The hyperplane class on the cohomology of a projective space has the hard Lefschetz property, and
the zero operator has it only on a space of degree zero.  It makes the dimensions symmetric, and the
operator is injective in negative degrees.  It is the property of triply graded modules
`Published3.Soergel.IsLefschetz` in one Hochschild degree.
-/

namespace Published3.HardLefschetzSanity

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {H : ℤ → Submodule k V}
  {L : Module.End k V}

/-- Value. The shift of the coordinates, which is the product with the hyperplane class on the
cohomology of the projective space of dimension `n`, has the hard Lefschetz property. -/
theorem isHardLefschetz_projectiveSpace (n : ℕ) :
    IsHardLefschetz (k := k) (V := Fin (n + 1) → k)
      (fun i => Submodule.pi Set.univ fun j : Fin (n + 1) => if 2 * (j : ℤ) - n = i then ⊤ else ⊥)
      (LinearMap.pi fun j : Fin (n + 1) =>
        if (j : ℕ) = 0 then 0 else LinearMap.proj (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1))) := by
  have hpow (m : ℕ) (v : Fin (n + 1) → k) (j : Fin (n + 1)) :
      ((LinearMap.pi fun j : Fin (n + 1) =>
        if (j : ℕ) = 0 then (0 : (Fin (n + 1) → k) →ₗ[k] k) else
          LinearMap.proj (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1))) ^ m : Module.End k _) v j =
      if h : (j : ℕ) < m then 0 else v ⟨(j : ℕ) - m, by omega⟩ := by
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.pi_apply]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · rw [LinearMap.proj_apply, ih, dif_pos (by simp only; omega)]
      · rw [LinearMap.proj_apply, ih, dif_neg (by simp only; omega)]
        exact congrArg v (Fin.ext (by simp only; omega))
  have hmem (i : ℤ) (v : Fin (n + 1) → k) :
      v ∈ Submodule.pi Set.univ (fun j : Fin (n + 1) =>
        if 2 * (j : ℤ) - n = i then (⊤ : Submodule k k) else ⊥) ↔
      ∀ j : Fin (n + 1), 2 * (j : ℤ) - n ≠ i → v j = 0 := by
    refine ⟨fun h j hj => ?_, fun h j _ => ?_⟩
    · simpa [hj] using h j trivial
    · by_cases hj : 2 * (j : ℤ) - n = i
      · simp [hj]
      · simp [hj, h j hj]
  refine ⟨fun i v hv => (hmem _ _).2 fun j hj => ?_,
    fun m => ⟨fun v hv => (hmem _ _).2 fun j hj => ?_,
      fun v hv w hw h => funext fun j => ?_, fun v hv => ?_⟩⟩
  · have h := hpow 1 v j
    rw [pow_one] at h
    rw [h]
    split_ifs with h1
    · rfl
    · exact (hmem _ _).1 hv _ (by simp only; omega)
  · rw [hpow]
    split_ifs with h1
    · rfl
    · exact (hmem _ _).1 hv _ (by simp only; omega)
  · by_cases hj : 2 * (j : ℤ) - n = -m
    · have h1 := congrFun h ⟨j + m, by omega⟩
      rw [hpow, hpow, dif_neg (by simp), dif_neg (by simp)] at h1
      simpa using h1
    · rw [(hmem _ _).1 hv j hj, (hmem _ _).1 hw j hj]
  · refine ⟨fun j => if h : (j : ℕ) + m < n + 1 then v ⟨j + m, h⟩ else 0,
      (hmem _ _).2 fun j hj => ?_, funext fun j => ?_⟩
    · split_ifs with h1
      · exact (hmem _ _).1 hv _ (by simp only; omega)
      · rfl
    · rw [hpow]
      split_ifs with h1 h2
      · exact ((hmem _ _).1 hv j (by omega)).symm
      · exact congrArg v (Fin.ext (by simp only; omega))
      · simp only at h2
        omega

/-- Value. The zero operator has the property only if all parts but that of degree zero vanish. -/
theorem isHardLefschetz_zero_iff : IsHardLefschetz H 0 ↔ ∀ i, i ≠ 0 → H i = ⊥ := by
  constructor
  · intro h i hi
    obtain ⟨m, rfl | rfl⟩ := i.eq_nat_or_neg
    · refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      obtain ⟨w, -, rfl⟩ := (h.bijOn m).surjOn hv
      rw [zero_pow (by simpa using hi), LinearMap.zero_apply]
    · refine (Submodule.eq_bot_iff _).2 fun v hv => (h.bijOn m).injOn hv (zero_mem _) ?_
      rw [zero_pow (by simpa using hi), LinearMap.zero_apply, LinearMap.zero_apply]
  · refine fun h => ⟨fun i v _ => zero_mem _, fun i => ?_⟩
    rcases eq_or_ne i 0 with rfl | hi
    · simpa [Module.End.coe_one] using Set.bijOn_id (H 0 : Set V)
    · rw [h _ (by simpa using hi), h _ (by simpa using hi)]
      simp

/-- Property. The parts of opposite degrees have the same dimension. -/
theorem finrank_eq_of_isHardLefschetz (h : IsHardLefschetz H L) (i : ℤ) :
    Module.finrank k (H (-i)) = Module.finrank k (H i) := by
  have key (m : ℕ) : Module.finrank k (H (-m)) = Module.finrank k (H m) :=
    (LinearEquiv.ofBijective ((L ^ m).restrict (h.bijOn m).mapsTo)
      (h.bijOn m).bijective).finrank_eq
  obtain ⟨m, rfl | rfl⟩ := i.eq_nat_or_neg
  · exact key m
  · rw [neg_neg]
    exact (key m).symm

/-- Property. The operator is injective on the parts of negative degree. -/
theorem injOn_of_isHardLefschetz (h : IsHardLefschetz H L) {i : ℤ} (hi : i < 0) :
    Set.InjOn L (H i) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -(m + 1 : ℕ) := ⟨(-i - 1).toNat, by omega⟩
  refine fun v hv w hw hvw => (h.bijOn (m + 1)).injOn hv hw ?_
  rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, hvw]

/-- Link. For a triply graded module in the Hochschild degree zero, with the internal degree `2 i`
and the homological degree `-i` on `H i`, this is the property `Published3.Soergel.IsLefschetz` for
the centre zero. -/
theorem isLefschetz_iff {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (H : ℤ → Submodule k V) (L : Module.End k V) :
    Soergel.IsLefschetz (fun a j b => if j = 0 ∧ a = -2 * b then H (-b) else ⊥) 0 L ↔
      IsHardLefschetz H L := by
  constructor
  · refine fun h => ⟨fun i v hv => ?_, fun m => ?_⟩
    · have h1 := h.mem (2 * i) 0 (-i) v
      rw [if_pos ⟨rfl, by ring⟩, if_pos ⟨rfl, by ring⟩, neg_neg] at h1
      have h2 := h1 hv
      rwa [neg_sub, sub_neg_eq_add, add_comm] at h2
    · have h1 := h.bijOn m (-2 * m) 0 m (by ring)
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, by ring⟩] at h1
      rwa [show -((m : ℤ) - 2 * m) = m by ring] at h1
  · refine fun h => ⟨fun a j b hP => ?_, fun a j b v hv => ?_, fun m a j b hm => ?_⟩
    · split_ifs at hP with h1
      · obtain ⟨rfl, rfl⟩ := h1
        exact ⟨-b, by ring⟩
      · exact absurd rfl hP
    · split_ifs at hv with h1
      · obtain ⟨rfl, rfl⟩ := h1
        rw [if_pos ⟨rfl, by ring⟩, show -(b - 2) = -b + 2 by ring]
        exact h.mem _ _ hv
      · rw [(Submodule.mem_bot k).1 hv, map_zero]
        exact zero_mem _
    · by_cases h1 : j = 0 ∧ a = -2 * b
      · obtain ⟨rfl, rfl⟩ := h1
        obtain rfl : b = m := by linarith
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, by ring⟩, show -((m : ℤ) - 2 * m) = m by ring]
        exact h.bijOn m
      · rw [if_neg h1, if_neg fun h2 => h1 ⟨h2.1, by linarith [h2.2]⟩]
        simp

end Published3.HardLefschetzSanity
