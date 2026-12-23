/-
Tests for `Canon.Published2.Rotation.Poles`: the poles of a group of rotations.
-/
import Canon.Lemmas.Links2.Rotation.UnitQuaternion
import Canon.Lemmas.Quaternion.FiniteSubgroups
import Canon.Published2.Rotation.Poles

/-!
# Tests for the poles of a rotation group

* A rotation other than the identity has exactly two poles, and they are opposite.
* So a finite group has finitely many poles, which it permutes.
* Values: the trivial group has no poles, the whole rotation group has all unit vectors as poles,
  and the half turn about the third axis has the two poles of this axis.
-/

namespace Published2.Rotation.PolesSanity

open scoped Quaternion

/-- The rotation group of Euclidean three-space. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- A unit vector is an imaginary quaternion with square `-1`. -/
theorem imaginary_mul_self_iff (x : EuclideanSpace ℝ (Fin 3)) :
    imaginary x * imaginary x = -1 ↔ ‖x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  constructor
  · intro h
    have := congrArg QuaternionAlgebra.re h
    simp at this
    simp
    linarith
  · intro h
    simp at h
    ext <;> simp
    · linarith
    all_goals ring

/-- The rotation of `p` keeps a vector exactly when `p` commutes with its imaginary quaternion. -/
theorem toEuclideanLin_eq_iff (p : Metric.sphere (0 : ℍ[ℝ]) 1) (x : EuclideanSpace ℝ (Fin 3)) :
    (ofUnitQuaternion p).1.toEuclideanLin x = x ↔ (p : ℍ[ℝ]) * imaginary x = imaginary x * p := by
  rw [← Quaternion.conj_eq_iff_commute, ← imaginary_conjMatrix_mulVec]
  exact ⟨fun h => congrArg (fun y : EuclideanSpace ℝ (Fin 3) => imaginary y) h,
    fun h => WithLp.ofLp_injective _ (imaginary_injective h)⟩

/-- A square root of `-1` is an imaginary quaternion. -/
theorem exists_imaginary_eq {w : ℍ[ℝ]} (hw : w * w = -1) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ imaginary u = w := by
  have h0 : w.re = 0 := by
    have h1 := congrArg QuaternionAlgebra.re hw
    have h2 := congrArg QuaternionAlgebra.imI hw
    have h3 := congrArg QuaternionAlgebra.imJ hw
    have h4 := congrArg QuaternionAlgebra.imK hw
    simp at h1 h2 h3 h4
    by_contra hne
    have h2' : w.imI = 0 := mul_left_cancel₀ hne (by linarith)
    have h3' : w.imJ = 0 := mul_left_cancel₀ hne (by linarith)
    have h4' : w.imK = 0 := mul_left_cancel₀ hne (by linarith)
    rw [h2', h3', h4'] at h1
    nlinarith [sq_nonneg w.re]
  have h : imaginary (WithLp.toLp 2 (coordinates w) : EuclideanSpace ℝ (Fin 3)) = w :=
    imaginary_coordinates h0
  exact ⟨_, (imaginary_mul_self_iff _).1 (by rw [h, hw]), h⟩

/-- **Two poles.** A rotation other than the identity keeps exactly two unit vectors, which are
opposite. -/
theorem exists_pole_pair {g : SO3} (hg : g ≠ 1) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 ∧ g.1.toEuclideanLin x = x ↔ x = u ∨ x = -u := by
  obtain ⟨p, rfl⟩ := ofUnitQuaternion_surjective g
  have hp : ¬ Quaternion.IsSign p := fun h => hg <| by
    rw [← map_one ofUnitQuaternion, ofUnitQuaternion_eq_iff]
    exact h.imp (fun h => (Subtype.ext h).symm) fun h => Subtype.ext (by simp [h])
  obtain ⟨r, s, w, hs, hw, he⟩ := Quaternion.exists_pole p hp
  have hc : (p : ℍ[ℝ]) * w = w * p := by rw [he]; exact Quaternion.commute_pole w
  obtain ⟨u, hu, rfl⟩ := exists_imaginary_eq hw
  have hneg : imaginary (-u : EuclideanSpace ℝ (Fin 3)) = -imaginary u := by ext <;> simp
  refine ⟨u, hu, fun x => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have h := Quaternion.eq_or_neg_of_pole hp ((imaginary_mul_self_iff x).2 h1)
      ((toEuclideanLin_eq_iff p x).1 h2) hw hc
    rw [← hneg] at h
    exact h.imp (fun h => WithLp.ofLp_injective _ (imaginary_injective h))
      fun h => WithLp.ofLp_injective _ (imaginary_injective h)
  · rintro (rfl | rfl)
    · exact ⟨hu, (toEuclideanLin_eq_iff p _).2 hc⟩
    · exact ⟨by rw [norm_neg, hu], by rw [map_neg, (toEuclideanLin_eq_iff p _).2 hc]⟩

/-- The trivial group has no poles. -/
theorem poles_bot : poles ⊥ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => by
    obtain ⟨-, g, hg, hg1, -⟩ := h
    exact hg1 (Subgroup.mem_bot.1 hg)

/-- Every unit vector is a pole of the whole rotation group: the half turn about it keeps it. -/
theorem poles_top : poles ⊤ = Metric.sphere 0 1 := by
  ext x
  refine ⟨fun h => mem_sphere_zero_iff_norm.2 h.1, fun h => ?_⟩
  have hx := mem_sphere_zero_iff_norm.1 h
  have hn : ‖imaginary x‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← norm_mul,
      (imaginary_mul_self_iff x).2 hx, norm_neg, norm_one, one_pow]
  let p : Metric.sphere (0 : ℍ[ℝ]) 1 := ⟨imaginary x, mem_sphere_zero_iff_norm.2 hn⟩
  refine ⟨hx, ofUnitQuaternion p, Subgroup.mem_top _, fun h1 => ?_, (toEuclideanLin_eq_iff p x).2 rfl⟩
  rw [← map_one ofUnitQuaternion, ofUnitQuaternion_eq_iff] at h1
  have h0 : (1 : ℍ[ℝ]).re = 0 := by
    rcases h1 with h1 | h1
    · exact congrArg (fun q : Metric.sphere (0 : ℍ[ℝ]) 1 => (q : ℍ[ℝ]).re) h1
    · exact (congrArg (fun q : Metric.sphere (0 : ℍ[ℝ]) 1 => (q : ℍ[ℝ]).re) h1).trans neg_zero
  exact one_ne_zero h0

/-- A finite group of rotations has finitely many poles. -/
theorem finite_poles (G : Subgroup SO3) [Finite G] : (poles G).Finite := by
  have h : ∀ g : SO3, g ≠ 1 →
      {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ g.1.toEuclideanLin x = x}.Finite := fun g hg => by
    obtain ⟨u, -, hu⟩ := exists_pole_pair hg
    exact ((Set.finite_singleton (-u)).insert u).subset fun x hx => (hu x).1 hx
  refine ((Set.toFinite (G : Set SO3)).biUnion (t := fun g =>
    {x | g ≠ 1 ∧ ‖x‖ = 1 ∧ g.1.toEuclideanLin x = x}) fun g _ => ?_).subset ?_
  · by_cases hg : g = 1
    · simp [hg]
    · exact (h g hg).subset fun x hx => hx.2
  · rintro x ⟨hx, g, hg, hg1, hgx⟩
    exact Set.mem_biUnion hg ⟨hg1, hx, hgx⟩

/-- The group permutes its poles. -/
theorem toEuclideanLin_mem_poles {G : Subgroup SO3} {g : SO3} (hg : g ∈ G)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ poles G) : g.1.toEuclideanLin x ∈ poles G := by
  obtain ⟨hx, h, hh, h1, hhx⟩ := hx
  have hmul : ∀ (a b : SO3) (y : EuclideanSpace ℝ (Fin 3)),
      (a * b).1.toEuclideanLin y = a.1.toEuclideanLin (b.1.toEuclideanLin y) := fun a b y => by
    refine WithLp.ofLp_injective _ ?_
    change (a.1 * b.1).mulVec y.ofLp = a.1.mulVec (b.1.mulVec y.ofLp)
    rw [Matrix.mulVec_mulVec]
  refine ⟨?_, g * h * g⁻¹, mul_mem (mul_mem hg hh) (inv_mem hg), fun e => h1 ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := ofUnitQuaternion_surjective g
    have e : imaginary ((ofUnitQuaternion p).1.toEuclideanLin x) =
        p * imaginary x * star (p : ℍ[ℝ]) := imaginary_conjMatrix_mulVec p x
    rw [← imaginary_mul_self_iff, e]
    exact Quaternion.conj_mul_conj_self p ((imaginary_mul_self_iff x).2 hx)
  · simpa using conj_eq_one_iff.1 e
  · rw [← hmul, inv_mul_cancel_right, hmul, hhx]

/-- The half turn about the third axis has the poles `±(0, 0, 1)`. -/
theorem poles_halfTurn (g : SO3) (hg : g.1 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1]) :
    poles (Subgroup.zpowers g) = {!₂[0, 0, 1], !₂[0, 0, -1]} := by
  have hg2 : g * g = 1 := Subtype.ext (by
    change g.1 * g.1 = 1
    rw [hg]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
  have hg1 : g ≠ 1 := fun h => by
    have h' : g.1 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := by rw [h]; rfl
    rw [hg] at h'
    norm_num at h'
  have hx : ∀ x : EuclideanSpace ℝ (Fin 3),
      g.1.toEuclideanLin x = x ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    have h : ∀ r, (g.1.toEuclideanLin x) r = ![-x 0, -x 1, x 2] r := fun r => by
      change g.1.mulVec x.ofLp r = _
      rw [hg]
      fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    constructor
    · intro e
      have h0 := h 0
      have h1 := h 1
      rw [e] at h0 h1
      simp at h0 h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      ext r
      rw [h]
      fin_cases r <;> simp [h0, h1]
  ext x
  constructor
  · rintro ⟨hn, h, hmem, h1, hh⟩
    obtain ⟨n, hgn⟩ := Subgroup.mem_zpowers_iff.1 hmem
    obtain rfl : g = h := by
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact absurd (by rw [← hgn, zpow_mul, zpow_two, hg2, one_zpow]) h1
      · rw [← hgn, zpow_add, zpow_mul, zpow_two, hg2, one_zpow, one_mul, zpow_one]
    obtain ⟨h0, h1⟩ := (hx x).1 hh
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h0,
      h1] at hn
    have h2 : x 2 = 1 ∨ x 2 = -1 := by simpa using hn
    refine h2.imp (fun h2 => ?_) fun h2 => ?_ <;> ext r <;> fin_cases r <;> simp [h0, h1, h2]
  · rintro (rfl | rfl)
    · exact ⟨by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three], g, Subgroup.mem_zpowers g, hg1,
        (hx _).2 ⟨rfl, rfl⟩⟩
    · exact ⟨by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three], g, Subgroup.mem_zpowers g, hg1,
        (hx _).2 ⟨rfl, rfl⟩⟩

end Published2.Rotation.PolesSanity
