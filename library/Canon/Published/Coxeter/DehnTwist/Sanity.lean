import Canon.Published.Coxeter.DehnTwist

/-!
# The twist automorphisms of Crisp and Paris: examples
-/

namespace Published.Coxeter.CrispParis.Sanity

open CategoryTheory

universe u

variable {S : Type u} [LinearOrder S] (M : CoxeterMatrix S)

/-- There is an edge from `r` to `s` if and only if `r = s` or `M r s = 3` and `r < s`. -/
theorem nonempty_edge_iff (r s : S) : Nonempty (Edge M r s) ↔ r = s ∨ M r s = 3 ∧ r < s := by
  constructor
  · rintro ⟨e⟩
    match r, s, e with
    | _, _, .loop _ => exact .inl rfl
    | _, _, .arrow _ _ h => exact .inr h
  · rintro (rfl | h)
    exacts [⟨.loop r⟩, ⟨.arrow r s h⟩]

/-- In type `A₃`, the graph has edges from `0` to `1` and from `1` to `2`, and no other edges besides
the loops. -/
theorem isJoined_typeA (s t : Fin 3) :
    IsJoined (CoxeterMatrix.A 3) s t ↔ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 2 := by
  revert s t
  decide

/-- An entry different from `2` and `3` gives no edge. -/
theorem not_isJoined_typeB : ¬ IsJoined (CoxeterMatrix.B 2) 0 1 := by
  decide

/-- There is at most one edge from `r` to `s`. -/
theorem subsingleton_edge (r s : S) : Subsingleton (Edge M r s) where
  allEq
    | .loop _, .loop _ => rfl
    | .arrow _ _ _, .arrow _ _ _ => rfl
    | .loop _, .arrow _ _ h => (lt_irrefl _ h.2).elim
    | .arrow _ _ h, .loop _ => (lt_irrefl _ h.2).elim

variable {M}

theorem not_isJoined_of_le {s t : S} (h : s ≤ t) : ¬ IsJoined M t s := fun k => h.not_gt k.2

theorem not_isJoined_of_ne {s t : S} (h : M s t ≠ 3) : ¬ IsJoined M s t := fun k => h k.1

/-- The twist at `t` fixes `α_s` if `s = t` or `M s t ≠ 3`. -/
theorem twist_alpha_eq_self {s t : S} (h : s = t ∨ M s t ≠ 3) (m : ℤ) :
    (twist M t m).hom.map (alpha M s) = alpha M s := by
  have h' : ¬ IsJoined M s t := h.elim (fun k => not_isJoined_of_le k.ge) not_isJoined_of_ne
  have h'' : ¬ IsJoined M t s := h.elim (fun k => not_isJoined_of_le k.le)
    fun k => not_isJoined_of_ne (M.symmetric s t ▸ k)
  exact (act_alpha t m s).trans (by simp [twistAlpha, before, after, h', h''])

/-- If there is an edge from `s` to `t`, then the `m`-th power of the twist at `t` sends `α_s` to
`β_{s,t} α_t ^ m β_{s,t}⁻¹ α_s`. -/
theorem twist_alpha_of_lt {s t : S} (h : IsJoined M s t) (m : ℤ) :
    (twist M t m).hom.map (alpha M s) =
      beta h ≫ (End.of (alpha M t) ^ m).asHom ≫ inv (beta h) ≫ alpha M s :=
  (act_alpha t m s).trans (by simp [twistAlpha, before, after, h, not_isJoined_of_le h.2.le])

/-- If there is an edge from `t` to `s`, then the `m`-th power of the twist at `t` sends `α_s` to
`α_s β_{t,s}⁻¹ α_t ^ (-m) β_{t,s}`. -/
theorem twist_alpha_of_gt {s t : S} (h : IsJoined M t s) (m : ℤ) :
    (twist M t m).hom.map (alpha M s) =
      alpha M s ≫ inv (beta h) ≫ (End.of (alpha M t) ^ (-m)).asHom ≫ beta h :=
  (act_alpha t m s).trans (by simp [twistAlpha, before, after, h, not_isJoined_of_le h.2.le])

/-- The twist at `t` fixes `β_{r,s}` unless `r < t < s`. -/
theorem twist_beta_eq_self {r s t : S} (h : IsJoined M r s) (k : t ≤ r ∨ s ≤ t) (m : ℤ) :
    (twist M t m).hom.map (beta h) = beta h :=
  (act_beta t m h).trans (if_neg fun l => k.elim l.1.not_ge l.2.not_ge)

/-- The twist at `t` fixes `β_{r,s}` if neither `r` nor `s` is joined to `t`. -/
theorem twist_beta_of_ne {r s t : S} (h : IsJoined M r s) (hr : M r t ≠ 3) (hs : M t s ≠ 3)
    (m : ℤ) : (twist M t m).hom.map (beta h) = beta h :=
  (act_beta t m h).trans
    (by simp [twistBeta, before, after, not_isJoined_of_ne hr, not_isJoined_of_ne hs])

/-- If `r < t < s` and `t` is joined to `r`, not to `s`, then the `m`-th power of the twist at `t`
sends `β_{r,s}` to `β_{r,t} α_t ^ m β_{r,t}⁻¹ β_{r,s}`. -/
theorem twist_beta_of_left {r s t : S} (h : IsJoined M r s) (hr : IsJoined M r t)
    (hs : M t s ≠ 3) (hts : t < s) (m : ℤ) :
    (twist M t m).hom.map (beta h) =
      beta hr ≫ (End.of (alpha M t) ^ m).asHom ≫ inv (beta hr) ≫ beta h :=
  (act_beta t m h).trans
    (by simp [twistBeta, before, after, hr, hr.2, hts, not_isJoined_of_ne hs])

/-- If `r < t < s` and `t` is joined to `s`, not to `r`, then the `m`-th power of the twist at `t`
sends `β_{r,s}` to `β_{r,s} β_{t,s}⁻¹ α_t ^ (-m) β_{t,s}`. -/
theorem twist_beta_of_right {r s t : S} (h : IsJoined M r s) (hr : M r t ≠ 3) (hrt : r < t)
    (hs : IsJoined M t s) (m : ℤ) :
    (twist M t m).hom.map (beta h) =
      beta h ≫ inv (beta hs) ≫ (End.of (alpha M t) ^ (-m)).asHom ≫ beta hs :=
  (act_beta t m h).trans
    (by simp [twistBeta, before, after, hs, hs.2, hrt, not_isJoined_of_ne hr])

/-- If `r < t < s` and `t` is joined to both, then the `m`-th power of the twist at `t` sends
`β_{r,s}` to `β_{r,t} α_t ^ m β_{r,t}⁻¹ β_{r,s} β_{t,s}⁻¹ α_t ^ (-m) β_{t,s}`. -/
theorem twist_beta_of_both {r s t : S} (h : IsJoined M r s) (hr : IsJoined M r t)
    (hs : IsJoined M t s) (m : ℤ) :
    (twist M t m).hom.map (beta h) =
      beta hr ≫ (End.of (alpha M t) ^ m).asHom ≫ inv (beta hr) ≫ beta h ≫ inv (beta hs) ≫
        (End.of (alpha M t) ^ (-m)).asHom ≫ beta hs :=
  (act_beta t m h).trans (by simp [twistBeta, before, after, hr, hr.2, hs, hs.2])

variable (M)

/-- The automorphism `twist M t m` is the `m`-th power of the Dehn twist at `t`. -/
theorem twist_eq_zpow (t : S) (m : ℤ) : twist M t m = twist M t 1 ^ m := by
  let f : Multiplicative ℤ →* Aut (Grpd.of (Quiver.FreeGroupoid (Graph M))) :=
    MonoidHom.mk' (fun m => twist M t m.toAdd) fun m n =>
      Iso.ext ((congrArg (twistFunctor M t) (add_comm m.toAdd n.toAdd)).trans
        (twistFunctor_comp M t n.toAdd m.toAdd).symm)
  have h := map_zpow f (Multiplicative.ofAdd 1) m
  rwa [← ofAdd_zsmul, smul_eq_mul, mul_one] at h

variable {M}

/-- The functor to the integers that counts how often a path runs around the annulus of `t`. -/
def winding (t : S) : Quiver.FreeGroupoid (Graph M) ⥤ SingleObj (Multiplicative ℤ) :=
  Quiver.FreeGroupoid.lift
    { obj := fun _ => SingleObj.star _
      map := fun {r s} _ => Multiplicative.ofAdd ((Pi.single t (Pi.single t 1) : S → S → ℤ) r s) }

/-- The number of times that a path runs around the annulus of `t`. -/
def wind (t : S) {r s : S} (f : vertex M r ⟶ vertex M s) : ℤ :=
  Multiplicative.toAdd (show Multiplicative ℤ from (winding t).map f)

theorem wind_comp (t : S) {q r s : S} (f : vertex M q ⟶ vertex M r)
    (g : vertex M r ⟶ vertex M s) : wind t (f ≫ g) = wind t f + wind t g :=
  (congrArg Multiplicative.toAdd ((winding t).map_comp f g)).trans (add_comm (wind t g) (wind t f))

theorem wind_id (t s : S) : wind t (𝟙 (vertex M s)) = 0 :=
  congrArg Multiplicative.toAdd ((winding t).map_id (vertex M s))

theorem wind_inv (t : S) {r s : S} (f : vertex M r ⟶ vertex M s) : wind t (inv f) = -wind t f := by
  rw [eq_neg_iff_add_eq_zero, ← wind_comp, IsIso.inv_hom_id, wind_id]

theorem wind_alpha (t s : S) : wind t (alpha M s) = if s = t then 1 else 0 := by
  refine (congrArg Multiplicative.toAdd (Category.id_comp (X := SingleObj.star (Multiplicative ℤ))
    (Y := SingleObj.star (Multiplicative ℤ)) _)).trans ?_
  change (Pi.single t (Pi.single t 1) : S → S → ℤ) s s = _
  split_ifs with h <;> simp [h]

theorem wind_beta {r s : S} (h : IsJoined M r s) (t : S) : wind t (beta h) = 0 := by
  refine (congrArg Multiplicative.toAdd (Category.id_comp (X := SingleObj.star (Multiplicative ℤ))
    (Y := SingleObj.star (Multiplicative ℤ)) _)).trans ?_
  change (Pi.single t (Pi.single t 1) : S → S → ℤ) r s = _
  by_cases k : r = t
  · simp [k, k ▸ h.2.ne']
  · simp [k]

theorem wind_zpow (t s : S) (m : ℤ) :
    wind t (End.of (alpha M s) ^ m).asHom = m * wind t (alpha M s) := by
  let f : End (vertex M s) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun f => Multiplicative.ofAdd (wind t f.asHom)) fun f g =>
      congrArg Multiplicative.ofAdd ((wind_comp t g.asHom f.asHom).trans (add_comm _ _))
  exact (congrArg Multiplicative.toAdd (map_zpow f (End.of (alpha M s)) m)).trans
    (smul_eq_mul m _)

/-- The `m`-th power of the twist at `t` adds `m` turns around the annulus of `t` to `α_s` if
`s < t` are joined, and `-m` turns if `t < s` are joined. -/
theorem wind_twist_alpha {s t : S} (h : M s t = 3) (hne : s ≠ t) (m : ℤ) :
    wind (r := s) (s := s) t ((twist M t m).hom.map (alpha M s)) = if s < t then m else -m := by
  refine (congrArg (wind t) (act_alpha t m s)).trans ?_
  rcases hne.lt_or_gt with l | l
  · have k : IsJoined M s t := ⟨h, l⟩
    have k' : ¬ IsJoined M t s := fun k' => l.not_gt k'.2
    simp [twistAlpha, before, after, k, k', l, hne, wind_comp, wind_inv, wind_zpow, wind_alpha]
  · have k : IsJoined M t s := ⟨(M.symmetric s t).symm.trans h, l⟩
    have k' : ¬ IsJoined M s t := fun k' => l.not_gt k'.2
    have k'' : wind t ((End.of (alpha M t) ^ m)⁻¹).asHom = -m := by
      rw [← zpow_neg, wind_zpow, wind_alpha, if_pos rfl, mul_one]
    simp [twistAlpha, before, after, k, k', k'', l.not_gt, hne, wind_comp, wind_inv, wind_alpha]

/-- The powers of the Dehn twist at `t` are distinct if `t` is joined to another vertex. -/
theorem twist_injective {s t : S} (h : M s t = 3) (hne : s ≠ t) :
    Function.Injective (twist M t) := by
  intro m n k
  have := congrArg (fun a : Aut (Grpd.of (Quiver.FreeGroupoid (Graph M))) =>
    Multiplicative.toAdd (show Multiplicative ℤ from (winding t).map (a.hom.map (alpha M s)))) k
  have h' : (if s < t then m else -m) = if s < t then n else -n :=
    ((wind_twist_alpha h hne m).symm.trans this).trans (wind_twist_alpha h hne n)
  split_ifs at h' <;> omega

/-- The Dehn twist at a vertex of the Coxeter matrix of type `A₂` is not trivial. -/
theorem twist_typeA_ne_one : twist (CoxeterMatrix.A 2) 1 1 ≠ 1 := by
  have h : twist (CoxeterMatrix.A 2) 1 0 = 1 := Iso.ext (id_eq_twistFunctor_zero _ 1).symm
  rw [← h]
  exact (twist_injective (s := 0) (by decide) (by decide)).ne one_ne_zero

end Published.Coxeter.CrispParis.Sanity
