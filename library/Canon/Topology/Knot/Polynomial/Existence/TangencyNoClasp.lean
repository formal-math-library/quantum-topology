import Canon.Topology.Knot.Polynomial.Existence.TangencyNoClaspSingle

open Set

namespace Khovanov.PlaneDiagram

variable {E F : PlaneDiagram} {W : Set (ℝ × ℝ)}

namespace TangencyArcs

/-- The only points of a closed interval missing from the open one are its two ends. -/
lemma eq_or_eq_of_Icc_not_Ioo {x y t : ℝ}
    (ht : t ∈ Icc x y) (hout : t ∉ Ioo x y) : t = x ∨ t = y := by
  by_cases hx : x < t
  · exact Or.inr (le_antisymm ht.2 (not_lt.1 fun hy => hout ⟨hx, hy⟩))
  · exact Or.inl (le_antisymm (not_lt.1 hx) ht.1)

/-- Where the two arcs of the second diagram of a tangency move meet in the plane, both parameters
are interior to their intervals. The reason is that an end of an arc lies on the frontier of `W`,
which the carrying homeomorphism fixes. So it is an end of an arc of the first diagram too, and
the pictures of the arcs of that diagram do not meet. -/
lemma mem_Ioo_of_over
    {γ : Fin 2 → Fin F.n} {lo hi : Fin 2 → ℝ}
    (hends : ∀ i, lo i < hi i ∧ hi i < lo i + 1 ∧
      (F.toFun (γ i) (lo i)).1 ∈ frontier W ∧ (F.toFun (γ i) (hi i)).1 ∈ frontier W ∧
        ∀ r ∈ Ioo (lo i) (hi i), (F.toFun (γ i) r).1 ∈ interior W)
    (hiso : ∃ (H : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
        (γ₀ : Fin 2 → Fin E.n) (lo₀ hi₀ : Fin 2 → ℝ) (ψ : Fin 2 → ℝ ≃ₜ ℝ),
      Continuous (fun v : unitInterval × ((ℝ × ℝ) × ℝ) => H v.1 v.2) ∧
      H 0 = Homeomorph.refl _ ∧
      (∀ τ v, v.1 ∉ interior W → H τ v = v) ∧
      Disjoint
        ((fun r => (E.toFun (γ₀ 0) r).1) '' Icc (lo₀ 0) (hi₀ 0))
        ((fun r => (E.toFun (γ₀ 1) r).1) '' Icc (lo₀ 1) (hi₀ 1)) ∧
      ∀ i,
        (lo₀ i < hi₀ i ∧
          InjOn (fun r => (E.toFun (γ₀ i) r).1) (Icc (lo₀ i) (hi₀ i)) ∧
          ∀ r ∈ Ioo (lo₀ i) (hi₀ i), (E.toFun (γ₀ i) r).1 ∈ interior W) ∧
        StrictMono (ψ i) ∧
        lo i = ψ i (lo₀ i) ∧
        hi i = ψ i (hi₀ i) ∧
        ∀ x, H 1 (E.toFun (γ₀ i) x) = F.toFun (γ i) (ψ i x))
    {s t : ℝ}
    (hs : s ∈ Icc (lo 0) (hi 0))
    (ht : t ∈ Icc (lo 1) (hi 1))
    (hst : (F.toFun (γ 0) s).1 = (F.toFun (γ 1) t).1) :
    s ∈ Ioo (lo 0) (hi 0) ∧
      t ∈ Ioo (lo 1) (hi 1) := by
  obtain ⟨H, γ₀, lo₀, hi₀, ψ, -, -, hfix, hdisj, harcs⟩ := hiso
  have hoff {z : ℝ × ℝ} (hz : z ∈ interior W) : z ∉ frontier W :=
    Set.disjoint_left.mp disjoint_interior_frontier hz
  -- The ends of the arcs lie on the frontier and come unmoved from the first diagram.
  have hfr : ∀ i x, x ∈ Icc (lo i) (hi i) → x ∉ Ioo (lo i) (hi i) →
      (F.toFun (γ i) x).1 ∈ frontier W ∧
        ∃ y, y ∈ Icc (lo₀ i) (hi₀ i) ∧ E.toFun (γ₀ i) y = F.toFun (γ i) x := by
    intro i x hx hn
    obtain ⟨⟨hlt, -⟩, -, hlo, hhi, hmove⟩ := harcs i
    obtain rfl | rfl := eq_or_eq_of_Icc_not_Ioo hx hn
    · exact ⟨(hends i).2.2.1, lo₀ i, left_mem_Icc.2 hlt.le,
        eq_of_frontier hfix (by rw [hmove, hlo]) (hends i).2.2.1⟩
    · exact ⟨(hends i).2.2.2.1, hi₀ i, right_mem_Icc.2 hlt.le,
        eq_of_frontier hfix (by rw [hmove, hhi]) (hends i).2.2.2.1⟩
  by_cases hz : (F.toFun (γ 0) s).1 ∈ interior W
  · exact ⟨not_not.1 fun hn => hoff hz (hfr 0 s hs hn).1,
      not_not.1 fun hn => hoff hz (by rw [hst]; exact (hfr 1 t ht hn).1)⟩
  · obtain ⟨-, y, hy, ey⟩ := hfr 0 s hs fun hn => hz ((hends 0).2.2.2.2 s hn)
    obtain ⟨-, w, hw, ew⟩ := hfr 1 t ht fun hn =>
      hz (by rw [hst]; exact (hends 1).2.2.2.2 t hn)
    have hwy : (E.toFun (γ₀ 1) w).1 = (E.toFun (γ₀ 0) y).1 := by rw [ey, ew, hst]
    exact (Set.disjoint_left.mp hdisj ⟨y, hy, rfl⟩ ⟨w, hw, hwy⟩).elim

/-- No clasp occurs between the two arcs of the second diagram of a tangency move: if the first
arc is the upper one at some crossing, then it is not the lower one at another. -/
theorem no_clasp
    (hmove : E.IsTangencyMove W F)
    {γ : Fin 2 → Fin F.n} {lo hi : Fin 2 → ℝ}
    (hends : ∀ i, lo i < hi i ∧ hi i < lo i + 1 ∧
      (F.toFun (γ i) (lo i)).1 ∈ frontier W ∧ (F.toFun (γ i) (hi i)).1 ∈ frontier W ∧
        ∀ r ∈ Ioo (lo i) (hi i), (F.toFun (γ i) r).1 ∈ interior W)
    (hpic : F.image ∩ W =
      ⋃ i, (fun r => (F.toFun (γ i) r).1) '' Icc (lo i) (hi i))
    (hmiss : ∀ x ∈ Icc (lo 0) (hi 0), ∀ y ∈ Icc (lo 1) (hi 1),
      F.toFun (γ 0) x ≠ F.toFun (γ 1) y)
    (hiso : ∃ (H : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
        (γ₀ : Fin 2 → Fin E.n) (lo₀ hi₀ : Fin 2 → ℝ) (ψ : Fin 2 → ℝ ≃ₜ ℝ),
      Continuous (fun v : unitInterval × ((ℝ × ℝ) × ℝ) => H v.1 v.2) ∧
      H 0 = Homeomorph.refl _ ∧
      (∀ τ v, v.1 ∉ interior W → H τ v = v) ∧
      Disjoint
        ((fun r => (E.toFun (γ₀ 0) r).1) '' Icc (lo₀ 0) (hi₀ 0))
        ((fun r => (E.toFun (γ₀ 1) r).1) '' Icc (lo₀ 1) (hi₀ 1)) ∧
      ∀ i,
        (lo₀ i < hi₀ i ∧
          InjOn (fun r => (E.toFun (γ₀ i) r).1) (Icc (lo₀ i) (hi₀ i)) ∧
          ∀ r ∈ Ioo (lo₀ i) (hi₀ i), (E.toFun (γ₀ i) r).1 ∈ interior W) ∧
        StrictMono (ψ i) ∧
        lo i = ψ i (lo₀ i) ∧
        hi i = ψ i (hi₀ i) ∧
        ∀ x, H 1 (E.toFun (γ₀ i) x) = F.toFun (γ i) (ψ i x))
    {s t s' t' : ℝ}
    (hs : s ∈ Icc (lo 0) (hi 0))
    (ht : t ∈ Icc (lo 1) (hi 1))
    (hs' : s' ∈ Icc (lo 0) (hi 0))
    (ht' : t' ∈ Icc (lo 1) (hi 1))
    (hst : (F.toFun (γ 0) s).1 = (F.toFun (γ 1) t).1)
    (habove : (F.toFun (γ 1) t).2 < (F.toFun (γ 0) s).2)
    (hst' : (F.toFun (γ 0) s').1 = (F.toFun (γ 1) t').1)
    (hbelow : (F.toFun (γ 0) s').2 < (F.toFun (γ 1) t').2) :
    False := by
  -- Both parameters can be read off from the crossing point.
  have huniq {x y u v : ℝ} (hx : x ∈ Icc (lo 0) (hi 0)) (hy : y ∈ Icc (lo 1) (hi 1))
      (hxy : (F.toFun (γ 0) x).1 = (F.toFun (γ 1) y).1)
      (hu : u ∈ Icc (lo 0) (hi 0)) (hv : v ∈ Icc (lo 1) (hi 1))
      (huv : (F.toFun (γ 0) u).1 = (F.toFun (γ 1) v).1)
      (hxu : (F.toFun (γ 0) x).1 = (F.toFun (γ 0) u).1) : x = u ∧ y = v :=
    Prod.mk.inj (pair_eq_of_over (fun i => (hends i).2.1) hmiss hx hy hxy hu hv huv hxu)
  have hdiff : (F.toFun (γ 0) s).1 ≠ (F.toFun (γ 0) s').1 := by
    intro heq
    obtain ⟨rfl, rfl⟩ := huniq hs ht hst hs' ht' hst' heq
    exact lt_irrefl _ (habove.trans hbelow)
  have htwo := hmove.2.2.2.2.2.1
  have hcr := mem_crossings_of_over hpic hmiss hs ht hst
  have hcr' := mem_crossings_of_over hpic hmiss hs' ht' hst'
  obtain ⟨hsi, hti⟩ := mem_Ioo_of_over hends hiso hs ht hst
  refine not_single_over hends hmiss hiso hsi hti hst habove fun x hx y hy hxy hge => ?_
  -- A crossing is one of the two given ones, and the second has the first arc below.
  obtain hz | hz := eq_or_eq_of_ncard_two htwo hcr hcr' hdiff
    (mem_crossings_of_over hpic hmiss hx hy hxy)
  · exact huniq hx hy hxy hs ht hst hz
  · obtain ⟨rfl, rfl⟩ := huniq hx hy hxy hs' ht' hst' hz
    exact (not_le.2 hbelow hge).elim

/-- The tangency lemma, step three: at all crossings in `W` of the second diagram of a tangency
move, the same one of its two arcs is the upper one. -/
theorem sameOver
    (hmove : E.IsTangencyMove W F)
    (γ : Fin 2 → Fin F.n) (lo hi : Fin 2 → ℝ)
    (hends : ∀ i, lo i < hi i ∧ hi i < lo i + 1 ∧
      (F.toFun (γ i) (lo i)).1 ∈ frontier W ∧ (F.toFun (γ i) (hi i)).1 ∈ frontier W ∧
        ∀ r ∈ Ioo (lo i) (hi i), (F.toFun (γ i) r).1 ∈ interior W)
    (hpic : F.image ∩ W =
      ⋃ i, (fun r => (F.toFun (γ i) r).1) '' Icc (lo i) (hi i))
    (hmiss : ∀ x ∈ Icc (lo 0) (hi 0), ∀ y ∈ Icc (lo 1) (hi 1),
      F.toFun (γ 0) x ≠ F.toFun (γ 1) y)
    (_ : ∀ k x, (F.toFun k x).1 ∈ W →
      ∃ i, ∃ r ∈ Icc (lo i) (hi i), F.toFun (γ i) r = F.toFun k x)
    (hiso : ∃ (H : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
        (γ₀ : Fin 2 → Fin E.n) (lo₀ hi₀ : Fin 2 → ℝ) (ψ : Fin 2 → ℝ ≃ₜ ℝ),
      Continuous (fun v : unitInterval × ((ℝ × ℝ) × ℝ) => H v.1 v.2) ∧
      H 0 = Homeomorph.refl _ ∧
      (∀ τ v, v.1 ∉ interior W → H τ v = v) ∧
      Disjoint
        ((fun r => (E.toFun (γ₀ 0) r).1) '' Icc (lo₀ 0) (hi₀ 0))
        ((fun r => (E.toFun (γ₀ 1) r).1) '' Icc (lo₀ 1) (hi₀ 1)) ∧
      ∀ i,
        (lo₀ i < hi₀ i ∧
          InjOn (fun r => (E.toFun (γ₀ i) r).1) (Icc (lo₀ i) (hi₀ i)) ∧
          ∀ r ∈ Ioo (lo₀ i) (hi₀ i), (E.toFun (γ₀ i) r).1 ∈ interior W) ∧
        StrictMono (ψ i) ∧
        lo i = ψ i (lo₀ i) ∧
        hi i = ψ i (hi₀ i) ∧
        ∀ x, H 1 (E.toFun (γ₀ i) x) = F.toFun (γ i) (ψ i x)) :
    ∃ i j : Fin 2, j ≠ i ∧
      ∀ z ∈ F.crossings ∩ W,
        ∃ s ∈ Icc (lo i) (hi i), ∃ t ∈ Icc (lo j) (hi j),
          F.IsCrossing z (γ i) s (γ j) t := by
  have hcross := crossings_between hmove hends hpic hmiss hiso
  have hsplit {x y : ℝ} (hx : x ∈ Icc (lo 0) (hi 0)) (hy : y ∈ Icc (lo 1) (hi 1))
      (hxy : (F.toFun (γ 0) x).1 = (F.toFun (γ 1) y).1) :
      (F.toFun (γ 0) x).2 < (F.toFun (γ 1) y).2 ∨
        (F.toFun (γ 1) y).2 < (F.toFun (γ 0) x).2 :=
    lt_or_gt_of_ne fun hh => hmiss x hx y hy (Prod.ext hxy hh)
  -- One crossing with the first arc on top decides all the others.
  by_cases htop : ∃ s ∈ Icc (lo 0) (hi 0), ∃ t ∈ Icc (lo 1) (hi 1),
      (F.toFun (γ 0) s).1 = (F.toFun (γ 1) t).1 ∧
        (F.toFun (γ 1) t).2 < (F.toFun (γ 0) s).2
  · obtain ⟨s, hs, t, ht, hst, habove⟩ := htop
    refine ⟨0, 1, by decide, fun z hz => ?_⟩
    obtain ⟨x, hx, y, hy, hxz, hyz⟩ := hcross z hz
    have hxy := hxz.trans hyz.symm
    exact ⟨x, hx, y, hy, hxz, hyz, (hsplit hx hy hxy).resolve_left fun hbelow =>
      no_clasp hmove hends hpic hmiss hiso hs ht hx hy hst habove hxy hbelow⟩
  · refine ⟨1, 0, by decide, fun z hz => ?_⟩
    obtain ⟨x, hx, y, hy, hxz, hyz⟩ := hcross z hz
    have hxy := hxz.trans hyz.symm
    exact ⟨y, hy, x, hx, hyz, hxz, (hsplit hx hy hxy).resolve_right fun habove =>
      htop ⟨x, hx, y, hy, hxy, habove⟩⟩

end TangencyArcs

namespace IsTangencyMove

/-- The diagram produced by a tangency move in `W` is layered in `W` by two arcs. -/
theorem exists_hasLayersIn
    (hmove : E.IsTangencyMove W F) : ∃ γ lo hi, F.HasLayersIn W (m := 2) γ lo hi :=
  TangencyArcs.exists_hasLayersIn_of_sameOver hmove (TangencyArcs.sameOver hmove)

end IsTangencyMove

end Khovanov.PlaneDiagram
