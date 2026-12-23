/-
The fold of a cylinder onto the cylinder of a glued surface.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.CappedMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Basic
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Fold
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# The cylinder of a surface folded onto the cylinder of a glued surface

The circles `a`, `b` of an extended surface are glued.  Off the centres of their caps the
cylinder `Σ̄ × [-1, 1]` is mapped to the cylinder of the glued capped surface: in open planes
about the two caps it is folded onto the outside of the discs, and then glued.  Exactly the
corresponding points of the two caps at one end come together, and exactly the seam at height `0`
is not reached, to which the points near the centres tend.

## Main definitions

* `BordismPresentation.ModularFunctor.pushed G D`: the folding and gluing.

## Main results

* `BordismPresentation.ModularFunctor.pushed_eq_iff`, `exists_pushed_eq`, `pushed_ne_seam`.
* `BordismPresentation.ModularFunctor.continuousWithinAt_pushed`.
* `BordismPresentation.ModularFunctor.eventually_pushed_mem`.
-/

open scoped Manifold Topology
open BordismB BordismB.ParametrizedSurface Metric Set Filter Function Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index}

/-- The reflection commutes with real multiples. -/
theorem seamReflection_smul (c : ℝ) (z : ℂ) : seamReflection (c • z) = c • seamReflection z := by
  simp [seamReflection, Complex.real_smul]

/-- The reflection is an involution. -/
theorem seamReflection_seamReflection (z : ℂ) : seamReflection (seamReflection z) = z := by
  simp [seamReflection]

/-- The fold commutes with the reflection. -/
theorem foldTube_seamReflection (z : ℂ) (t : ℝ) :
    foldTube (seamReflection z, t) = (seamReflection (foldTube (z, t)).1, (foldTube (z, t)).2) := by
  simp only [foldTube, norm_seamReflection, seamReflection_smul]

section Caps

variable (G : Gluing S a b T)

/-- Outside the open caps `a`, `b` a point is on the surface or in a cap that stays. -/
theorem mem_body_or_disc {x : S.surface.carrier} (hx : x ∈ pairBody S a b) :
    x ∈ S.body ∨ ∃ j, ∃ z ∈ ball (0 : ℂ) 1, S.disc (G.keep j) z = x := by
  by_cases hb : x ∈ S.body
  · exact Or.inl hb
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hb)
  have hi : i ∈ range G.keep := by
    rw [G.range_keep]
    rintro (rfl | rfl)
    · exact hx (Or.inl (mem_image_of_mem _ hz))
    · exact hx (Or.inr (mem_image_of_mem _ hz))
  obtain ⟨j, rfl⟩ := hi
  exact Or.inr ⟨j, z, hz, rfl⟩

/-- A point of a glued circle is on the surface. -/
theorem disc_mem_pairBody_of_mem_sphere {i : S.index} {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    S.disc i z ∈ pairBody S a b := by
  have h : S.disc i z ∈ (⋃ j, S.disc j '' ball 0 1)ᶜ := disc_mem_body_of_mem_sphere i hz
  exact fun h' => h (h'.elim (fun h' => mem_iUnion.2 ⟨a, h'⟩) fun h' => mem_iUnion.2 ⟨b, h'⟩)

/-- The caps that stay avoid the open caps `a`, `b`. -/
theorem keep_disc_mem_pairBody (j : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    S.disc (G.keep j) z ∈ pairBody S a b := by
  have hj : G.keep j ∈ ({a, b}ᶜ : Set S.index) := G.range_keep.subset (mem_range_self j)
  rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
  · exact hj (Or.inl (disc_eq_disc_imp (ball_subset_closedBall hw) hz e).1.symm)
  · exact hj (Or.inr (disc_eq_disc_imp (ball_subset_closedBall hw) hz e).1.symm)

end Caps

/-- The cylinder over the capped surface folded in the planes `D a`, `D b`. -/
def foldDouble (D : S.index → ℂ → S.surface.carrier) (a b : S.index)
    (p : S.surface.carrier × ℝ) : S.surface.carrier × ℝ := by
  classical
  exact if p.1 ∈ range (D a) then
      Prod.map (D a) id (foldTube (invFun (D a) p.1, p.2))
    else if p.1 ∈ range (D b) then Prod.map (D b) id (foldTube (invFun (D b) p.1, p.2))
    else p

/-- The cylinder folded and glued. -/
def pushed (G : Gluing S a b T) (D : S.index → ℂ → S.surface.carrier)
    (p : S.surface.carrier × ℝ) : T.surface.carrier × ℝ :=
  Prod.map (cappedMap G) id (foldDouble D a b p)

/-- The cylinder over the surface off the centres of the caps `a`, `b`. -/
def offAxes (S : ParametrizedSurface) (a b : S.index) : Set (S.surface.carrier × ℝ) :=
  {p | p.1 ≠ S.disc a 0 ∧ p.1 ≠ S.disc b 0 ∧ |p.2| ≤ 1}

variable {G : Gluing S a b T} {D : S.index → ℂ → S.surface.carrier}
  (hD : ∀ i, IsOpenEmbedding (D i)) (hDe : ∀ i, EqOn (D i) (S.disc i) (closedBall 0 1))
  (hDd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) (hab : a ≠ b)

include hD hDd hab

/-- The fold in the plane of a glued circle. -/
theorem foldDouble_apply {i : S.index} (hi : i = a ∨ i = b) (z : ℂ) (t : ℝ) :
    foldDouble D a b (D i z, t) = Prod.map (D i) id (foldTube (z, t)) := by
  rcases hi with rfl | rfl
  · rw [foldDouble, if_pos (mem_range_self z), leftInverse_invFun (hD i).injective z]
  · rw [foldDouble, if_neg, if_pos (mem_range_self z), leftInverse_invFun (hD i).injective z]
    exact fun h => disjoint_left.1 (hDd hab) h (mem_range_self z)

omit hD hDd hab in
/-- Outside the two planes nothing moves. -/
theorem foldDouble_of_notMem {p : S.surface.carrier × ℝ} (ha : p.1 ∉ range (D a))
    (hb : p.1 ∉ range (D b)) : foldDouble D a b p = p := by
  rw [foldDouble, if_neg ha, if_neg hb]

/-- Outside the discs of radius two nothing moves. -/
theorem foldDouble_of_notMem_ball {p : S.surface.carrier × ℝ}
    (hp : p.1 ∉ D a '' ball 0 2 ∪ D b '' ball 0 2) : foldDouble D a b p = p := by
  have key : ∀ i, i = a ∨ i = b → p.1 ∈ range (D i) → foldDouble D a b p = p := by
    rintro i hi ⟨z, hz⟩
    have h2 : 2 ≤ ‖z‖ := le_of_not_gt fun h => hp (by
      rcases hi with rfl | rfl
      exacts [Or.inl ⟨z, mem_ball_zero_iff.2 h, hz⟩, Or.inr ⟨z, mem_ball_zero_iff.2 h, hz⟩])
    obtain ⟨x, t⟩ := p
    subst hz
    rw [foldDouble_apply hD hDd hab hi, foldTube_of_two_le h2]
    rfl
  by_cases ha : p.1 ∈ range (D a)
  · exact key a (Or.inl rfl) ha
  by_cases hb : p.1 ∈ range (D b)
  · exact key b (Or.inr rfl) hb
  exact foldDouble_of_notMem ha hb

include hDe

omit hD hab in
/-- A cap that stays is outside the two planes. -/
theorem keep_disc_notMem (G : Gluing S a b T) (j : T.index) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    S.disc (G.keep j) z ∉ range (D a) ∧ S.disc (G.keep j) z ∉ range (D b) := by
  have hj : G.keep j ∈ ({a, b}ᶜ : Set S.index) := G.range_keep.subset (mem_range_self j)
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hj
  rw [← hDe (G.keep j) hz]
  exact ⟨disjoint_left.1 (hDd hj.1) (mem_range_self z),
    disjoint_left.1 (hDd hj.2) (mem_range_self z)⟩

omit hab in
/-- The points of the plane of a glued circle outside its open disc are outside both open caps. -/
theorem plane_mem_pairBody {i : S.index} {z : ℂ} (hz : 1 ≤ ‖z‖) : D i z ∈ pairBody S a b :=
  fun h => mem_body_of_one_le_norm hD hDe hDd i hz
    (h.elim (fun h => mem_iUnion.2 ⟨a, h⟩) fun h => mem_iUnion.2 ⟨b, h⟩)

/-- Away from the axes a folded point is outside the open caps `a`, `b`. -/
theorem foldDouble_mem {p : S.surface.carrier × ℝ} (hp : p ∈ offAxes S a b) :
    (foldDouble D a b p).1 ∈ pairBody S a b ∧ |(foldDouble D a b p).2| ≤ 1 := by
  obtain ⟨x, t⟩ := p
  obtain ⟨hxa, hxb, ht⟩ := hp
  have key : ∀ i, i = a ∨ i = b → ∀ z, x = D i z →
      (foldDouble D a b (x, t)).1 ∈ pairBody S a b ∧ |(foldDouble D a b (x, t)).2| ≤ 1 := by
    rintro i hi z rfl
    have hz : z ≠ 0 := by
      rintro rfl
      rw [hDe i (mem_closedBall_self zero_le_one)] at hxa hxb
      rcases hi with rfl | rfl
      exacts [hxa rfl, hxb rfl]
    rw [foldDouble_apply hD hDd hab hi]
    exact ⟨plane_mem_pairBody hD hDe hDd (one_le_norm_foldTube hz ht),
      abs_foldTube_snd_le (p := (z, t)) ht⟩
  by_cases ha : x ∈ range (D a)
  · exact ha.elim fun z hz => key a (Or.inl rfl) z hz.symm
  by_cases hb : x ∈ range (D b)
  · exact hb.elim fun z hz => key b (Or.inr rfl) z hz.symm
  rw [foldDouble_of_notMem ha hb]
  refine ⟨fun h => ?_, ht⟩
  rcases h with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · exact ha ⟨w, hDe a (ball_subset_closedBall hw)⟩
  · exact hb ⟨w, hDe b (ball_subset_closedBall hw)⟩

/-- The fold is injective off the axes. -/
theorem injOn_foldDouble : InjOn (foldDouble D a b) (offAxes S a b) := by
  rintro ⟨x, t⟩ ⟨hxa, hxb, ht⟩ ⟨x', t'⟩ ⟨hxa', hxb', ht'⟩ e
  have hcase : ∀ {y : S.surface.carrier}, y ≠ S.disc a 0 → y ≠ S.disc b 0 →
      (∃ i, (i = a ∨ i = b) ∧ ∃ z ≠ (0 : ℂ), y = D i z) ∨
        (y ∉ range (D a) ∧ y ∉ range (D b)) := by
    intro y hya hyb
    by_cases ha : y ∈ range (D a)
    · obtain ⟨z, rfl⟩ := ha
      refine Or.inl ⟨a, Or.inl rfl, z, fun h => hya ?_, rfl⟩
      rw [h, hDe a (mem_closedBall_self zero_le_one)]
    by_cases hb : y ∈ range (D b)
    · obtain ⟨z, rfl⟩ := hb
      refine Or.inl ⟨b, Or.inr rfl, z, fun h => hyb ?_, rfl⟩
      rw [h, hDe b (mem_closedBall_self zero_le_one)]
    exact Or.inr ⟨ha, hb⟩
  rcases hcase hxa hxb with ⟨i, hi, z, hz, rfl⟩ | ⟨ha, hb⟩ <;>
    rcases hcase hxa' hxb' with ⟨i', hi', z', hz', rfl⟩ | ⟨ha', hb'⟩
  · rw [foldDouble_apply hD hDd hab hi, foldDouble_apply hD hDd hab hi'] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain rfl : i = i' := by
      by_contra h
      exact disjoint_left.1 (hDd h) (mem_range_self _) ⟨_, e₁.symm⟩
    have h := injOn_foldTube (x₁ := (z, t)) ⟨hz, abs_le.1 ht⟩ (x₂ := (z', t'))
      ⟨hz', abs_le.1 ht'⟩ (Prod.ext ((hD i).injective e₁) e₂)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl
  · rw [foldDouble_apply hD hDd hab hi, foldDouble_of_notMem ha' hb'] at e
    have h : x' ∈ range (D i) := ⟨_, (Prod.ext_iff.1 e).1⟩
    rcases hi with rfl | rfl
    exacts [absurd h ha', absurd h hb']
  · rw [foldDouble_apply hD hDd hab hi', foldDouble_of_notMem ha hb] at e
    have h : x ∈ range (D i') := ⟨_, (Prod.ext_iff.1 e).1.symm⟩
    rcases hi' with rfl | rfl
    exacts [absurd h ha, absurd h hb]
  · rwa [foldDouble_of_notMem ha hb, foldDouble_of_notMem ha' hb'] at e

/-- A folded point is on a glued circle exactly when it comes from an end of that cap. -/
theorem foldDouble_eq_disc {i : S.index} (hi : i = a ∨ i = b) {p : S.surface.carrier × ℝ}
    (hp : p ∈ offAxes S a b) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    (e : (foldDouble D a b p).1 = S.disc i w) :
    ∃ z ≠ (0 : ℂ), ‖z‖ ≤ 1 ∧ |p.2| = 1 ∧ p.1 = S.disc i z ∧ w = ‖z‖⁻¹ • z ∧
      (foldDouble D a b p).2 = ‖z‖ * p.2 := by
  obtain ⟨x, t⟩ := p
  obtain ⟨hxa, hxb, ht⟩ := hp
  have hw' : D i w = S.disc i w := hDe i (sphere_subset_closedBall hw)
  have hx : x ∈ range (D i) := by
    by_contra hx
    have key : ∀ i', i' = a ∨ i' = b → i ≠ i' → x ∈ range (D i') → False := by
      rintro i' hi' hne ⟨z, rfl⟩
      rw [foldDouble_apply hD hDd hab hi'] at e
      exact disjoint_left.1 (hDd hne) ⟨w, hw'⟩ ⟨_, e⟩
    by_cases ha : x ∈ range (D a)
    · exact key a (Or.inl rfl) (fun h => hx (h ▸ ha)) ha
    by_cases hb : x ∈ range (D b)
    · exact key b (Or.inr rfl) (fun h => hx (h ▸ hb)) hb
    rw [foldDouble_of_notMem ha hb] at e
    exact hx ⟨w, hw'.trans e.symm⟩
  obtain ⟨z, rfl⟩ := hx
  have hz : z ≠ 0 := by
    rintro rfl
    rw [hDe i (mem_closedBall_self zero_le_one)] at hxa hxb
    rcases hi with rfl | rfl
    exacts [hxa rfl, hxb rfl]
  rw [foldDouble_apply hD hDd hab hi] at e ⊢
  have e' : (foldTube (z, t)).1 = w := (hD i).injective (e.trans hw'.symm)
  have hn : ‖(foldTube (z, t)).1‖ = 1 := e'.symm ▸ mem_sphere_zero_iff_norm.1 hw
  obtain ⟨h₁, h₂⟩ := (norm_foldTube_eq_one_iff hz ht).1 hn
  have hf := foldTube_of_norm_le_one (p := (z, t)) h₁ h₂
  exact ⟨z, hz, h₁, h₂, hDe i (mem_closedBall_zero_iff.2 h₁), by rw [← e', hf],
    by show (foldTube (z, t)).2 = _; rw [hf]⟩

/-- Every point outside the open caps is reached, except the glued circles at height `0`. -/
theorem exists_foldDouble_eq {y : S.surface.carrier} (hy : y ∈ pairBody S a b) {H : ℝ}
    (hH : |H| ≤ 1)
    (hne : H = 0 → y ∉ S.disc a '' sphere 0 1 ∧ y ∉ S.disc b '' sphere 0 1) :
    ∃ p ∈ offAxes S a b, foldDouble D a b p = (y, H) := by
  have key : ∀ i, i = a ∨ i = b → ∀ w, y = D i w →
      ∃ p ∈ offAxes S a b, foldDouble D a b p = (y, H) := by
    rintro i hi w rfl
    have hw : 1 ≤ ‖w‖ := le_of_not_gt fun h => by
      have hb : D i w ∈ S.disc i '' ball 0 1 :=
        ⟨w, mem_ball_zero_iff.2 h, (hDe i (mem_closedBall_zero_iff.2 h.le)).symm⟩
      rcases hi with rfl | rfl
      exacts [hy (Or.inl hb), hy (Or.inr hb)]
    obtain ⟨z, hz, t, ht, e⟩ := surjOn_foldTube hw hH (or_iff_not_imp_right.2 fun h0 h1 => by
      obtain ⟨h2, h3⟩ := hne (not_not.1 h0)
      have hs : D i w ∈ S.disc i '' sphere 0 1 :=
        ⟨w, mem_sphere_zero_iff_norm.2 h1, (hDe i (mem_closedBall_zero_iff.2 h1.le)).symm⟩
      rcases hi with rfl | rfl
      exacts [h2 hs, h3 hs])
    refine ⟨(D i z, t), ⟨fun h => ?_, fun h => ?_, abs_le.2 ht⟩, ?_⟩
    · change D i z = S.disc a 0 at h
      rw [← hDe a (mem_closedBall_self zero_le_one)] at h
      rcases eq_or_ne i a with rfl | hne'
      · exact hz ((hD i).injective h)
      · exact disjoint_left.1 (hDd hne') ⟨z, h⟩ (mem_range_self _)
    · change D i z = S.disc b 0 at h
      rw [← hDe b (mem_closedBall_self zero_le_one)] at h
      rcases eq_or_ne i b with rfl | hne'
      · exact hz ((hD i).injective h)
      · exact disjoint_left.1 (hDd hne') ⟨z, h⟩ (mem_range_self _)
    · rw [foldDouble_apply hD hDd hab hi, e]
      rfl
  by_cases ha : y ∈ range (D a)
  · exact ha.elim fun z hz => key a (Or.inl rfl) z hz.symm
  by_cases hb : y ∈ range (D b)
  · exact hb.elim fun z hz => key b (Or.inr rfl) z hz.symm
  exact ⟨(y, H), ⟨fun h => ha ⟨0, (hDe a (mem_closedBall_self zero_le_one)).trans h.symm⟩,
    fun h => hb ⟨0, (hDe b (mem_closedBall_self zero_le_one)).trans h.symm⟩, hH⟩,
    foldDouble_of_notMem ha hb⟩

omit hDe in
/-- The fold is continuous off the axes. -/
theorem continuousAt_foldDouble {p : S.surface.carrier × ℝ} (ha : p.1 ≠ D a 0)
    (hb : p.1 ≠ D b 0) : ContinuousAt (foldDouble D a b) p := by
  obtain ⟨x, t⟩ := p
  have key : ∀ i, i = a ∨ i = b → ∀ z ≠ (0 : ℂ), x = D i z →
      ContinuousAt (foldDouble D a b) (x, t) := by
    rintro i hi z hz rfl
    set e := (hD i).toOpenPartialHomeomorph with he
    have hinv : ContinuousAt (fun p : S.surface.carrier × ℝ => (e.symm p.1, p.2)) (D i z, t) :=
      ((e.continuousAt_symm (by simp [he])).comp continuousAt_fst).prodMk continuousAt_snd
    have hf : ContinuousAt foldTube (z, t) :=
      continuousOn_foldTube.continuousAt ((isOpen_ne.preimage continuous_fst).mem_nhds hz)
    have hez : e.symm (D i z) = z := e.left_inv (by simp [he])
    have hc : ContinuousAt (fun p : S.surface.carrier × ℝ =>
        Prod.map (D i) id (foldTube (e.symm p.1, p.2))) (D i z, t) :=
      ((hD i).continuous.prodMap continuous_id).continuousAt.comp
        (ContinuousAt.comp_of_eq hf hinv (by rw [hez]))
    refine hc.congr ?_
    filter_upwards [(((hD i).isOpen_range).preimage continuous_fst).mem_nhds
      (show (D i z, t).1 ∈ range (D i) from mem_range_self z)] with q hq
    obtain ⟨x, s⟩ := q
    obtain ⟨w, rfl⟩ := hq
    rw [foldDouble_apply hD hDd hab hi, show e.symm (D i w) = w from e.left_inv (by simp [he])]
  by_cases hxa : x ∈ range (D a)
  · obtain ⟨z, rfl⟩ := hxa
    exact key a (Or.inl rfl) z (fun h => ha (h ▸ rfl)) rfl
  by_cases hxb : x ∈ range (D b)
  · obtain ⟨z, rfl⟩ := hxb
    exact key b (Or.inr rfl) z (fun h => hb (h ▸ rfl)) rfl
  have hK : IsClosed (D a '' closedBall 0 2 ∪ D b '' closedBall 0 2) :=
    (((isCompact_closedBall _ _).image (hD a).continuous).isClosed).union
      ((isCompact_closedBall _ _).image (hD b).continuous).isClosed
  refine continuousAt_id.congr ?_
  filter_upwards [(hK.isOpen_compl.preimage continuous_fst).mem_nhds
    (show (x, t).1 ∈ (D a '' closedBall 0 2 ∪ D b '' closedBall 0 2)ᶜ from
      fun h => h.elim (fun ⟨z, _, hz⟩ => hxa ⟨z, hz⟩) fun ⟨z, _, hz⟩ => hxb ⟨z, hz⟩)] with q hq
  exact (foldDouble_of_notMem_ball hD hDd hab fun h =>
    hq (h.imp (fun h => image_mono ball_subset_closedBall h)
      fun h => image_mono ball_subset_closedBall h)).symm

/-- **Exactly the corresponding points of the two caps at one end come together.** -/
theorem pushed_eq_iff {p p' : S.surface.carrier × ℝ} (hp : p ∈ offAxes S a b)
    (hp' : p' ∈ offAxes S a b) :
    pushed G D p = pushed G D p' ↔ p = p' ∨ p'.2 = p.2 ∧ |p.2| = 1 ∧
      ∃ z ∈ closedBall (0 : ℂ) 1, (p.1 = S.disc a z ∧ p'.1 = S.disc b (seamReflection z)) ∨
        (p'.1 = S.disc a z ∧ p.1 = S.disc b (seamReflection z)) := by
  constructor
  swap
  · rintro (rfl | ⟨ht, h1, z, hz, h⟩)
    · rfl
    obtain ⟨x, t⟩ := p
    obtain ⟨x', t'⟩ := p'
    change t' = t at ht
    subst t'
    have hz' : seamReflection z ∈ closedBall (0 : ℂ) 1 := by simpa [norm_seamReflection] using hz
    have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    have key : ∀ {q q' : S.surface.carrier × ℝ}, q ∈ offAxes S a b → q' ∈ offAxes S a b →
        q.2 = t → q'.2 = t → q.1 = S.disc a z → q'.1 = S.disc b (seamReflection z) →
        pushed G D q = pushed G D q' := by
      rintro ⟨u, s⟩ ⟨u', s'⟩ hq hq' rfl e e' e''
      change s' = s at e
      change u = S.disc a z at e'
      change u' = S.disc b (seamReflection z) at e''
      subst e e' e''
      have hz0 : z ≠ 0 := fun h => hq.1 (by rw [h])
      have hs : ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 := by
        simp [norm_ne_zero_iff.2 hz0]
      rw [pushed, pushed, ← hDe a hz, ← hDe b hz', foldDouble_apply hD hDd hab (Or.inl rfl),
        foldDouble_apply hD hDd hab (Or.inr rfl), foldTube_seamReflection,
        foldTube_of_norm_le_one (p := (z, _)) hn h1]
      refine Prod.ext ?_ rfl
      have hs' : seamReflection (‖z‖⁻¹ • z) ∈ sphere (0 : ℂ) 1 := by
        simpa [norm_seamReflection] using hs
      show cappedMap G (D a (‖z‖⁻¹ • z)) = cappedMap G (D b (seamReflection (‖z‖⁻¹ • z)))
      rw [hDe a (sphere_subset_closedBall hs), hDe b (sphere_subset_closedBall hs')]
      exact (cappedMap_eq_iff G (disc_mem_pairBody_of_mem_sphere hs)
          (disc_mem_pairBody_of_mem_sphere hs')).2
        (Or.inr (Or.inl ⟨_, hs, rfl, rfl⟩))
    rcases h with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact key hp hp' rfl rfl e e'
    · exact (key hp' hp rfl rfl e e').symm
  intro e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  rcases (cappedMap_eq_iff G (foldDouble_mem hD hDe hDd hab hp).1
    (foldDouble_mem hD hDe hDd hab hp').1).1 e₁ with h | h
  · exact Or.inl (injOn_foldDouble hD hDe hDd hab hp hp' (Prod.ext h e₂))
  have key : ∀ {q q' : S.surface.carrier × ℝ}, q ∈ offAxes S a b → q' ∈ offAxes S a b →
      (foldDouble D a b q).2 = (foldDouble D a b q').2 →
      S.Seam a b (foldDouble D a b q).1 (foldDouble D a b q').1 →
      q'.2 = q.2 ∧ |q.2| = 1 ∧ ∃ z ∈ closedBall (0 : ℂ) 1,
        q.1 = S.disc a z ∧ q'.1 = S.disc b (seamReflection z) := by
    rintro q q' hq hq' eH ⟨w, hw, ea, eb⟩
    have hw' : seamReflection w ∈ sphere (0 : ℂ) 1 := by simpa [norm_seamReflection] using hw
    obtain ⟨z, hz, hz1, hq1, hqx, hwz, hH⟩ :=
      foldDouble_eq_disc hD hDe hDd hab (Or.inl rfl) hq hw ea
    obtain ⟨z', hz', hz1', hq1', hqx', hwz', hH'⟩ :=
      foldDouble_eq_disc hD hDe hDd hab (Or.inr rfl) hq' hw' eb
    rw [hH, hH'] at eH
    have hn : ‖z‖ = ‖z'‖ := by
      have := congrArg abs eH
      rwa [abs_mul, abs_mul, hq1, hq1', mul_one, mul_one, abs_norm, abs_norm] at this
    refine ⟨(mul_left_cancel₀ (norm_ne_zero_iff.2 hz') (hn ▸ eH)).symm, hq1, z,
      mem_closedBall_zero_iff.2 hz1, hqx, ?_⟩
    have h2 : seamReflection (‖z‖⁻¹ • z) = ‖z'‖⁻¹ • z' := hwz ▸ hwz'
    rw [seamReflection_smul, hn] at h2
    rw [hqx', smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hz')) h2]
  rcases h with h | h
  · obtain ⟨h₁, h₂, z, hz, h₃⟩ := key hp hp' e₂ h
    exact Or.inr ⟨h₁, h₂, z, hz, Or.inl h₃⟩
  · obtain ⟨h₁, h₂, z, hz, h₃⟩ := key hp' hp e₂.symm h
    exact Or.inr ⟨h₁.symm, h₁ ▸ h₂, z, hz, Or.inr h₃⟩

/-- The seam at height `0` is not reached. -/
theorem pushed_ne_seam {p : S.surface.carrier × ℝ} (hp : p ∈ offAxes S a b) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) : pushed G D p ≠ (cappedMap G (S.disc a w), 0) := by
  intro e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  have hmem := (foldDouble_mem hD hDe hDd hab hp).1
  have key : ∀ i, i = a ∨ i = b → ∀ u ∈ sphere (0 : ℂ) 1,
      (foldDouble D a b p).1 ≠ S.disc i u := by
    intro i hi u hu h
    obtain ⟨z, hz, -, ht, -, -, hH⟩ := foldDouble_eq_disc hD hDe hDd hab hi hp hu h
    rw [show (foldDouble D a b p).2 = 0 from e₂] at hH
    rcases mul_eq_zero.1 hH.symm with h | h
    · exact hz (norm_eq_zero.1 h)
    · rw [h, abs_zero] at ht
      exact zero_ne_one ht
  rcases (cappedMap_eq_iff G hmem (disc_mem_pairBody_of_mem_sphere hw)).1 e₁ with
    h | ⟨u, hu, h, h'⟩ | ⟨u, hu, h, h'⟩
  · exact key a (Or.inl rfl) w hw h
  · exact key a (Or.inl rfl) u hu h
  · exact key b (Or.inr rfl) _ (by simpa [norm_seamReflection] using hu) h'

/-- Everything else is reached. -/
theorem exists_pushed_eq (y : T.surface.carrier) {H : ℝ} (hH : |H| ≤ 1)
    (hne : H = 0 → y ∉ cappedMap G '' (S.disc a '' sphere 0 1)) :
    ∃ p ∈ offAxes S a b, pushed G D p = (y, H) := by
  obtain ⟨x, hx, rfl⟩ := surjOn_cappedMap G (mem_univ y)
  obtain ⟨p, hp, e⟩ := exists_foldDouble_eq hD hDe hDd hab hx hH fun h0 =>
    ⟨fun h => hne h0 (mem_image_of_mem _ h), fun ⟨u, hu, hux⟩ => by
      have hu' : seamReflection u ∈ sphere (0 : ℂ) 1 := by simpa [norm_seamReflection] using hu
      refine hne h0 ⟨_, mem_image_of_mem _ hu', (cappedMap_eq_iff G
          (disc_mem_pairBody_of_mem_sphere hu') hx).2
        (Or.inr (Or.inl ⟨_, hu', rfl, ?_⟩))⟩
      rw [← hux]
      show _ = S.disc b (seamReflection (seamReflection u))
      rw [seamReflection_seamReflection]⟩
  exact ⟨p, hp, by rw [pushed, e]; rfl⟩

/-- Folding and gluing is continuous off the axes. -/
theorem continuousWithinAt_pushed {p : S.surface.carrier × ℝ} (hp : p ∈ offAxes S a b) :
    ContinuousWithinAt (pushed G D) (offAxes S a b) p := by
  have hc : ContinuousAt (foldDouble D a b) p := by
    refine continuousAt_foldDouble hD hDd hab ?_ ?_
    · rw [hDe a (mem_closedBall_self zero_le_one)]; exact hp.1
    · rw [hDe b (mem_closedBall_self zero_le_one)]; exact hp.2.1
  refine ContinuousWithinAt.prodMk ?_ (continuous_snd.continuousAt.comp hc).continuousWithinAt
  exact ContinuousWithinAt.comp (g := cappedMap G) (f := Prod.fst ∘ foldDouble D a b)
    ((continuousOn_cappedMap G) _ (foldDouble_mem hD hDe hDd hab hp).1)
    (continuous_fst.continuousAt.comp hc).continuousWithinAt
    fun q hq => (foldDouble_mem hD hDe hDd hab hq).1

/-- **Near the axes folded points are near the seam at height `0`.** -/
theorem eventually_pushed_mem {θ : ℂ} (hθ : θ ∈ sphere (0 : ℂ) 1)
    {O : Set (T.surface.carrier × ℝ)} (hO : O ∈ 𝓝 (cappedMap G (S.disc a θ), (0 : ℝ))) :
    ∀ᶠ v in 𝓝 (θ, (0 : ℝ)), 0 < v.2 → ‖v.1‖ = 1 → ∀ t ∈ Icc (-1 : ℝ) 1,
      pushed G D (D a (v.2 • v.1), t) ∈ O ∧
        pushed G D (D b (seamReflection (v.2 • v.1)), t) ∈ O := by
  have hθ' : seamReflection θ ∈ sphere (0 : ℂ) 1 := by simpa [norm_seamReflection] using hθ
  have hseam : cappedMap G (S.disc b (seamReflection θ)) = cappedMap G (S.disc a θ) :=
    (cappedMap_eq_iff G (disc_mem_pairBody_of_mem_sphere hθ')
        (disc_mem_pairBody_of_mem_sphere hθ)).2
      (Or.inr (Or.inr ⟨θ, hθ, rfl, rfl⟩))
  have hside : ∀ i, i = a ∨ i = b → ∀ w₀ ∈ sphere (0 : ℂ) 1,
      cappedMap G (S.disc i w₀) = cappedMap G (S.disc a θ) →
      ∀ᶠ q in 𝓝 (w₀, (0 : ℝ)), 1 ≤ ‖q.1‖ → Prod.map (cappedMap G ∘ D i) id q ∈ O := by
    intro i _ w₀ hw₀ e
    have hc : ContinuousWithinAt (Prod.map (cappedMap G ∘ D i) id)
        {q : ℂ × ℝ | 1 ≤ ‖q.1‖} (w₀, (0 : ℝ)) := by
      refine ContinuousWithinAt.prodMk ?_ continuous_snd.continuousWithinAt
      exact ContinuousWithinAt.comp (g := cappedMap G) (f := D i ∘ Prod.fst)
        ((continuousOn_cappedMap G) _ (plane_mem_pairBody hD hDe hDd
          (mem_sphere_zero_iff_norm.1 hw₀).ge))
        (((hD i).continuous.comp continuous_fst).continuousWithinAt)
        fun q hq => plane_mem_pairBody hD hDe hDd hq
    have h0 : Prod.map (cappedMap G ∘ D i) id (w₀, (0 : ℝ)) = (cappedMap G (S.disc a θ), 0) := by
      simp [hDe i (sphere_subset_closedBall hw₀), e]
    exact eventually_nhdsWithin_iff.1 (hc (h0.symm ▸ hO))
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 ((hside a (Or.inl rfl) θ hθ rfl).and
    ((Continuous.tendsto' (f := fun q : ℂ × ℝ => (seamReflection q.1, q.2))
      (((Complex.continuous_conj.comp continuous_fst).neg).prodMk continuous_snd) (θ, (0 : ℝ))
      (seamReflection θ, 0) rfl).eventually (hside b (Or.inr rfl) _ hθ' hseam)))
  have hε' : 0 < min ε 1 / 3 := by positivity
  filter_upwards [Metric.ball_mem_nhds (θ, (0 : ℝ)) hε'] with v hv hs hv1 t ht
  obtain ⟨u, s⟩ := v
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hv
  have hm := min_le_left ε 1
  have hm' := min_le_right ε 1
  change 0 < s at hs
  change ‖u‖ = 1 at hv1
  have hn : ‖s • u‖ = s := by rw [norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have hsu : s • u ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact hs.ne')
  have hs1 : s ≤ 1 := by linarith [(abs_lt.1 hv.2).2]
  have hta : |t| ≤ 1 := abs_le.2 ht
  have hR1 : 1 ≤ foldRadius s t := one_le_foldRadius hta
  have hR2 : foldRadius s t ≤ 1 + s := foldRadius_le hs.le hs1
  have hH : |foldHeight s t| ≤ s := (abs_foldHeight_le hs.le hta).trans (min_le_left _ _)
  have hf : foldTube (s • u, t) = (foldRadius s t • u, foldHeight s t) := by
    rw [foldTube]
    simp only [hn, smul_smul, div_mul_cancel₀ _ hs.ne']
  have hd : dist (foldRadius s t • u, foldHeight s t) (θ, (0 : ℝ)) < ε := by
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    refine ⟨?_, by linarith [(abs_lt.1 hv.2).2]⟩
    calc dist (foldRadius s t • u) θ ≤ dist (foldRadius s t • u) u + dist u θ :=
          dist_triangle _ _ _
      _ < ε := by
        have : dist (foldRadius s t • u) u = foldRadius s t - 1 := by
          rw [dist_eq_norm, show foldRadius s t • u - u = (foldRadius s t - 1) • u by
            rw [sub_smul, one_smul], norm_smul, hv1, mul_one, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
        linarith [(abs_lt.1 hv.2).2]
  obtain ⟨h1, h2⟩ := hεs hd
  have hnR : ‖foldRadius s t • u‖ = foldRadius s t := by
    rw [norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  constructor
  · rw [pushed, foldDouble_apply hD hDd hab (Or.inl rfl), hf]
    exact h1 (hnR.symm ▸ hR1)
  · rw [pushed, foldDouble_apply hD hDd hab (Or.inr rfl), foldTube_seamReflection, hf]
    exact h2 (((norm_seamReflection _).trans hnR).symm ▸ hR1)

end BordismPresentation.ModularFunctor

end
