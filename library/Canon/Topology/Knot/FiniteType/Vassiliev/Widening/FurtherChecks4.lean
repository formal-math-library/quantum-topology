import Canon.Topology.Knot.FiniteType.Vassiliev


namespace VassilievRealizationAgreement

open LinearChordDiagram

theorem pair_lt_two_mul_degree {D : LinearChordDiagram} {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

def succMod (N k : ℕ) : ℕ := if k + 1 < N then k + 1 else 0

def predMod (N x : ℕ) : ℕ := if x = 0 then N - 1 else x - 1

theorem succMod_lt {N k : ℕ} (h : k < N) : succMod N k < N := by
  unfold succMod; split_ifs <;> omega

theorem predMod_lt {N x : ℕ} (h : x < N) : predMod N x < N := by
  unfold predMod; split_ifs <;> omega

theorem predMod_succMod {N k : ℕ} (h : k < N) : predMod N (succMod N k) = k := by
  unfold succMod
  by_cases h1 : k + 1 < N
  · rw [if_pos h1]
    unfold predMod
    rw [if_neg (by omega)]
    omega
  · rw [if_neg h1]
    unfold predMod
    rw [if_pos rfl]
    omega

theorem succMod_predMod {N x : ℕ} (h : x < N) : succMod N (predMod N x) = x := by
  unfold succMod predMod; split_ifs <;> omega

theorem succMod_eq_mod {N k : ℕ} (h : k < N) : succMod N k = (k + 1) % N := by
  unfold succMod
  split_ifs with h1
  · exact (Nat.mod_eq_of_lt h1).symm
  · rw [show k + 1 = N by omega, Nat.mod_self]

theorem predMod_eq_mod {N x : ℕ} (h : x < N) : predMod N x = (x + (N - 1)) % N := by
  unfold predMod
  split_ifs with h1
  · rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show x + (N - 1) = (x - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def rotStep (D : LinearChordDiagram) : LinearChordDiagram where
  degree := D.degree
  pair k := if k < 2 * D.degree then predMod (2 * D.degree) (D.pair (succMod (2 * D.degree) k))
    else k
  pair_pair k := by
    by_cases hk : k < 2 * D.degree
    · have h1 := succMod_lt hk
      have h2 := pair_lt_two_mul_degree h1
      have h3 := predMod_lt h2
      rw [if_pos hk, if_pos h3, succMod_predMod h2, D.pair_pair, predMod_succMod hk]
    · rw [if_neg hk, if_neg hk]
  pair_eq_self k := by
    by_cases hk : k < 2 * D.degree
    · rw [if_pos hk]
      constructor
      · intro h
        exfalso
        have h1 := succMod_lt hk
        have h2 := congrArg (succMod (2 * D.degree)) h
        rw [succMod_predMod (pair_lt_two_mul_degree h1)] at h2
        exact absurd ((D.pair_eq_self _).1 h2) (by omega)
      · intro h
        omega
    · rw [if_neg hk]
      exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem isRotation_rotStep (D : LinearChordDiagram) : D.IsCutShift (rotStep D) := by
  refine ⟨rfl, fun i hi => ?_⟩
  change (if i < 2 * D.degree then predMod (2 * D.degree) (D.pair (succMod (2 * D.degree) i))
    else i) = _
  rw [if_pos hi, succMod_eq_mod hi,
    predMod_eq_mod (pair_lt_two_mul_degree (succMod_eq_mod hi ▸ succMod_lt hi))]

theorem eq_of_pair_eq {D E : LinearChordDiagram} (hd : E.degree = D.degree)
    (hp : ∀ i < 2 * D.degree, E.pair i = D.pair i) : E = D := by
  refine LinearChordDiagram.ext hd (funext fun i => ?_)
  by_cases hi : i < 2 * D.degree
  · exact hp i hi
  · rw [(E.pair_eq_self i).2 (by omega), (D.pair_eq_self i).2 (by omega)]

theorem eq_rotStep_of_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    E = rotStep D := by
  have h1 := isRotation_rotStep D
  refine (eq_of_pair_eq (h.1.trans h1.1.symm) fun i hi => ?_).trans rfl
  rw [h.2 i (h1.1 ▸ hi), h1.2 i (h1.1 ▸ hi)]

theorem iterate_rotStep_spec (D : LinearChordDiagram) (k : ℕ) :
    (rotStep^[k] D).degree = D.degree ∧ ∀ i < 2 * D.degree,
      ((rotStep^[k] D).pair i + k) % (2 * D.degree) = D.pair ((i + k) % (2 * D.degree)) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    change (D.pair i + 0) % (2 * D.degree) = D.pair ((i + 0) % (2 * D.degree))
    rw [add_zero, add_zero, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (pair_lt_two_mul_degree hi)]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hE, hp⟩ := ih
    refine ⟨hE, fun i hi => ?_⟩
    change ((if i < 2 * (rotStep^[k] D).degree then predMod (2 * (rotStep^[k] D).degree)
      ((rotStep^[k] D).pair (succMod (2 * (rotStep^[k] D).degree) i)) else i) + (k + 1)) %
        (2 * D.degree) = _
    rw [hE, if_pos hi]
    have hs := succMod_lt hi
    have hx := pair_lt_two_mul_degree (D := rotStep^[k] D) (hE ▸ hs)
    rw [hE] at hx
    have key : (predMod (2 * D.degree) ((rotStep^[k] D).pair (succMod (2 * D.degree) i)) +
        (k + 1)) % (2 * D.degree) =
          ((rotStep^[k] D).pair (succMod (2 * D.degree) i) + k) % (2 * D.degree) := by
      unfold predMod
      split_ifs with h0
      · rw [h0, show 2 * D.degree - 1 + (k + 1) = k + 2 * D.degree by omega, Nat.add_mod_right,
          zero_add]
      · rw [show (rotStep^[k] D).pair (succMod (2 * D.degree) i) - 1 + (k + 1) =
          (rotStep^[k] D).pair (succMod (2 * D.degree) i) + k by omega]
    rw [key, hp _ hs]
    congr 1
    unfold succMod
    split_ifs with h1
    · rw [show i + 1 + k = i + (k + 1) by omega]
    · rw [show i + (k + 1) = k + 2 * D.degree by omega, Nat.add_mod_right, zero_add]

theorem iterate_rotStep_two_mul_degree (D : LinearChordDiagram) :
    rotStep^[2 * D.degree] D = D := by
  obtain ⟨hd, hp⟩ := iterate_rotStep_spec D (2 * D.degree)
  refine eq_of_pair_eq hd fun i hi => ?_
  have h := hp i hi
  have hlt := pair_lt_two_mul_degree (D := rotStep^[2 * D.degree] D) (hd ▸ hi)
  rw [hd] at hlt
  rwa [Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hi] at h

theorem rotStep_eq_self_of_degree_eq_zero {D : LinearChordDiagram} (h : D.degree = 0) :
    rotStep D = D :=
  eq_of_pair_eq rfl fun i hi => by omega

theorem exists_iterate_rotStep_eq_self (D : LinearChordDiagram) (k : ℕ) :
    ∃ m, rotStep^[m] (rotStep^[k] D) = D := by
  by_cases h : D.degree = 0
  · exact ⟨0, Function.iterate_fixed (rotStep_eq_self_of_degree_eq_zero h) k⟩
  · refine ⟨(2 * D.degree - 1) * k, ?_⟩
    rw [← Function.iterate_add_apply,
      show (2 * D.degree - 1) * k + k = 2 * D.degree * k by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)],
      Function.iterate_mul]
    exact Function.iterate_fixed (iterate_rotStep_two_mul_degree D) k

theorem mk_eq_mk_iff_exists_iterate (D E : LinearChordDiagram) :
    ChordDiagram.mk D = ChordDiagram.mk E ↔ ∃ k, E = rotStep^[k] D := by
  constructor
  · intro h
    have h' : Relation.EqvGen LinearChordDiagram.IsCutShift D E := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel x y hxy => exact ⟨1, eq_rotStep_of_isRotation hxy⟩
    | refl x => exact ⟨0, rfl⟩
    | symm x y _ ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨m, hm⟩ := exists_iterate_rotStep_eq_self x k
      exact ⟨m, by rw [hk, hm]⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨k, hk⟩ := ih1
      obtain ⟨l, hl⟩ := ih2
      exact ⟨l + k, by rw [hl, hk, Function.iterate_add_apply]⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Quot.sound (isRotation_rotStep _))

theorem mk_eq_mk_iff (D E : LinearChordDiagram) :
    ChordDiagram.mk D = ChordDiagram.mk E ↔ E.degree = D.degree ∧ ∃ k, ∀ i < 2 * D.degree,
      (E.pair i + k) % (2 * D.degree) = D.pair ((i + k) % (2 * D.degree)) := by
  rw [mk_eq_mk_iff_exists_iterate]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(iterate_rotStep_spec D k).1, k, (iterate_rotStep_spec D k).2⟩
  · rintro ⟨hd, k, hk⟩
    obtain ⟨hd', hp⟩ := iterate_rotStep_spec D k
    refine ⟨k, (eq_of_pair_eq (hd.trans hd'.symm) fun i hi => ?_)⟩
    rw [hd'] at hi
    have h1 := pair_lt_two_mul_degree (D := E) (hd ▸ hi)
    have h2 := pair_lt_two_mul_degree (D := rotStep^[k] D) (hd' ▸ hi)
    rw [hd] at h1
    rw [hd'] at h2
    have hm : E.pair i + k ≡ (rotStep^[k] D).pair i + k [MOD 2 * D.degree] :=
      (hk i hi).trans (hp i hi).symm
    have hm' := Nat.ModEq.add_right_cancel' k hm
    unfold Nat.ModEq at hm'
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm'

end VassilievRealizationAgreement
