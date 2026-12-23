import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Rim
import Mathlib.Data.List.Rotate

/-!
# Changing the sides of a scheme of polygons

Turning a polygon, renaming its sides, changing its sheet and moving points along its sides give
isomorphic schemes.

## Main definitions

* `Canon.PolygonScheme.Iso.Carries`: an isomorphism carries a side onto a side.

## Main results

* `Canon.PolygonScheme.exists_iso_of_sides`: polygons turned, sides renamed and reparametrised,
  sheets changed;
* `Canon.PolygonScheme.exists_iso_reverse`: polygons turned round;
* `Canon.PolygonScheme.exists_iso_subdivide`: sides cut up.
-/

noncomputable section

open Set Metric

namespace Canon

namespace PolygonScheme

variable {ι ι' ι'' α α' α'' G : Type*} [Group G] {P : PolygonScheme ι α G}
  {Q : PolygonScheme ι' α' G} {R : PolygonScheme ι'' α'' G}

/-- The isomorphism carries side `k` of polygon `i` on the first sheet onto side `k'` of polygon
`i'` on the sheet of `g`, by the map `u` of parameters. -/
def Iso.Carries (e : Iso P Q) (i : ι) (k : ℕ) (i' : ι') (k' : ℕ) (g : G) (u : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, e.toHomeomorph (P.pt 1 i (polygonPoint (P.word i).length (k + s))) =
    Q.pt g i' (polygonPoint (Q.word i').length (k' + u s))

theorem Iso.Carries.trans {e : Iso P Q} {e' : Iso Q R} {i : ι} {k : ℕ} {i' : ι'} {k' : ℕ}
    {i'' : ι''} {k'' : ℕ} {g g' : G} {u u' : ℝ → ℝ} (h : e.Carries i k i' k' g u)
    (h' : e'.Carries i' k' i'' k'' g' u') (hu : MapsTo u (Icc 0 1) (Icc 0 1)) :
    (e.trans e').Carries i k i'' k'' (g * g') (u' ∘ u) := fun s hs => by
  change e'.toHomeomorph (e.toHomeomorph _) = _
  rw [h s hs, show Q.pt g i' _ = g • Q.pt 1 i' _ by rw [smul_pt, mul_one],
    show e'.toHomeomorph (g • _) = _ from e'.map_smul g _]
  exact (congrArg (g • ·) (h' _ (hu hs))).trans (smul_pt _ _ _ _ _)

/-- Maps of the polygons that send glued sides onto sides with suitable parameters and shifts are
compatible. -/
theorem isCompatible_of_sides (f : ι → C(closedBall (0 : ℂ) 1, Q.Realisation))
    (τ : α × Bool → α' × Bool) (hτ : ∀ a, τ (flipSide a) = flipSide (τ a)) (h : ι → G)
    (u : α × Bool → ℝ → ℝ) (hu : ∀ a, MapsTo (u a) (Icc 0 1) (Icc 0 1))
    (hflip : ∀ ⦃i j k l a⦄, P.IsSide i k a → P.IsSide j l (flipSide a) →
      ∀ s ∈ Icc (0 : ℝ) 1, u (flipSide a) (1 - s) = 1 - u a s)
    (hw : ∀ ⦃i j k l a⦄, P.IsSide i k a → P.IsSide j l (flipSide a) →
      h i * Q.weight (τ a) = P.weight a * h j)
    (H : ∀ ⦃i j k l a⦄, P.IsSide i k a → P.IsSide j l (flipSide a) → ∃ i' k',
      Q.IsSide i' k' (τ a) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        f i (polygonPoint (P.word i).length (k + s)) =
          Q.pt (h i) i' (polygonPoint (Q.word i').length (k' + u a s))) :
    P.IsCompatible f := by
  intro i j k l a s hk hl hs
  obtain ⟨i', k', hk', e⟩ := H hk hl
  obtain ⟨j', l', hl', e'⟩ := H hl ((flipSide_flipSide a).symm ▸ hk)
  rw [hτ] at hl'
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [e s hs, Q.pt_eq_of_isSide hk' hl' (hu a hs), hw hk hl, e' _ hs', hflip hk hl s hs, smul_pt]

omit [Group G] in
theorem IsSide.lt {i : ι} {k : ℕ} {a : α × Bool} (h : P.IsSide i k a) :
    k < (P.word i).length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- Polygons turned, their sides renamed and reparametrised, and their sheets changed. -/
theorem exists_iso_of_sides (e : ι ≃ ι') (τ : α × Bool → α' × Bool)
    (hτ : ∀ a, τ (flipSide a) = flipSide (τ a)) (hτi : Function.Injective τ) (h : ι → G)
    (r : ι → ℕ) (u : α × Bool → ℝ → ℝ) (hne : ∀ i, P.word i ≠ [])
    (hword : ∀ i, Q.word (e i) = ((P.word i).rotate (r i)).map τ)
    (hu : ∀ a, ContinuousOn (u a) (Icc 0 1) ∧ StrictMonoOn (u a) (Icc 0 1) ∧
      u a 0 = 0 ∧ u a 1 = 1)
    (hflip : ∀ ⦃i j k l a⦄, P.IsSide i k a → P.IsSide j l (flipSide a) →
      ∀ s ∈ Icc (0 : ℝ) 1, u (flipSide a) (1 - s) = 1 - u a s)
    (hw : ∀ ⦃i j k l a⦄, P.IsSide i k a → P.IsSide j l (flipSide a) →
      h i * Q.weight (τ a) = P.weight a * h j) :
    ∃ E : Iso P Q, ∀ i k a, P.IsSide i k a →
      ∃ k', Q.IsSide (e i) k' (τ a) ∧ E.Carries i k (e i) k' (h i) (u a) := by
  have hn : ∀ i, 0 < (P.word i).length := fun i => List.length_pos_iff.2 (hne i)
  have hlen : ∀ i, (Q.word (e i)).length = (P.word i).length := fun i => by simp [hword]
  have hmaps : ∀ a, MapsTo (u a) (Icc 0 1) (Icc 0 1) := fun a s hs =>
    ⟨(hu a).2.2.1 ▸ (hu a).2.1.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
      (hu a).2.2.2 ▸ (hu a).2.1.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩
  have hR : ∀ i, ∃ S : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      ∀ k' < (P.word i).length, ∀ s ∈ Icc (0 : ℝ) 1,
        S (polygonPoint (P.word i).length (((k' + r i) % (P.word i).length : ℕ) + s)) =
          polygonPoint (P.word i).length (k' + u ((P.word i)[(k' + r i) % (P.word i).length]'
            (Nat.mod_lt _ (hn i))) s) := by
    intro i
    set n := (P.word i).length with hnd
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (hn i)
    obtain ⟨S, hS⟩ := exists_rimHomeomorph (hn i)
      (fun k s => ((k : ℝ) - r i + if hk : k < n then u (P.word i)[k] s else 0) / n)
      (fun k => ((k : ℝ) - r i) / n) (fun k hk => by
        obtain ⟨hc, hm, h0, h1⟩ := hu (P.word i)[k]
        have hkn : k < n := hk
        simp only [hkn, ↓reduceDIte]
        refine ⟨(continuousOn_const.add hc).div_const _,
          fun x hx y hy hxy => div_lt_div_of_pos_right (by linarith [hm hx hy hxy]) hnR,
          by simp [h0], ?_⟩
        push_cast
        rw [h1]
        ring)
      (by field_simp; ring)
    refine ⟨S, fun k' hk' s hs => ?_⟩
    have hk : (k' + r i) % n < n := Nat.mod_lt _ (hn i)
    rw [hS _ hk s hs, dif_pos hk, ← polygonPoint_eq_rimTurnPoint,
      ← polygonPoint_add_mul n _ ((k' + r i) / n)]
    congr 1
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (k' + r i) n)
    push_cast at this
    linarith
  choose S hS using hR
  have hside : ∀ i k', k' < (P.word i).length →
      P.IsSide i ((k' + r i) % (P.word i).length)
        ((P.word i)[(k' + r i) % (P.word i).length]'(Nat.mod_lt _ (hn i))) ∧
      Q.IsSide (e i) k' (τ ((P.word i)[(k' + r i) % (P.word i).length]'
        (Nat.mod_lt _ (hn i)))) := fun i k' hk' => by
    refine ⟨List.getElem?_eq_getElem _, ?_⟩
    simp [IsSide, hword, List.map_rotate, hk']
  have hfind : ∀ i k a, P.IsSide i k a → ∃ k', k' < (P.word i).length ∧
      Q.IsSide (e i) k' (τ a) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        S i (polygonPoint (P.word i).length (k + s)) =
          polygonPoint (P.word i).length (k' + u a s) := by
    intro i k a hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    set n := (P.word i).length with hnd
    have he : ((k + r i * (n - 1)) % n + r i) % n = k := by
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (hn i), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    refine ⟨(k + r i * (n - 1)) % n, Nat.mod_lt _ (hn i), ?_⟩
    have h1 := (hside i _ (Nat.mod_lt (k + r i * (n - 1)) (hn i))).2
    have h2 := hS i _ (Nat.mod_lt (k + r i * (n - 1)) (hn i))
    simp only [← hnd, he] at h1 h2
    exact ⟨h1, h2⟩
  let f : ι → C(closedBall (0 : ℂ) 1, Q.Realisation) := fun i =>
    ⟨fun z => Q.pt (h i) (e i) (S i z), (Q.continuous_pt _ _).comp (S i).continuous⟩
  let f' : ι' → C(closedBall (0 : ℂ) 1, P.Realisation) := fun i' =>
    ⟨fun z => P.pt (h (e.symm i'))⁻¹ (e.symm i') ((S (e.symm i')).symm z),
      (P.continuous_pt _ _).comp (S (e.symm i')).symm.continuous⟩
  have hf : P.IsCompatible f := isCompatible_of_sides f τ hτ h u hmaps hflip hw
    fun i j k l a hk _ => by
      obtain ⟨k', -, hk', hs⟩ := hfind i k a hk
      refine ⟨e i, k', hk', fun s hs' => ?_⟩
      change Q.pt (h i) (e i) (S i _) = _
      rw [hs s hs', hlen]
  have hf' : Q.IsCompatible f' := by
    intro i' j' k' l' b t hk hl ht
    obtain ⟨i, rfl⟩ := e.surjective i'
    obtain ⟨j, rfl⟩ := e.surjective j'
    have hk₀ : k' < (P.word i).length := hlen i ▸ hk.lt
    have hl₀ : l' < (P.word j).length := hlen j ▸ hl.lt
    obtain ⟨hP, hQ⟩ := hside i k' hk₀
    obtain ⟨hP', hQ'⟩ := hside j l' hl₀
    have hb := Option.some.inj (hk.symm.trans hQ)
    have hb' := Option.some.inj (hl.symm.trans hQ')
    have h1 := hS i k' hk₀
    have h2 := hS j l' hl₀
    generalize (P.word i)[(k' + r i) % (P.word i).length]'(Nat.mod_lt _ (hn i)) = a at hP h1 hb
    generalize (P.word j)[(l' + r j) % (P.word j).length]'(Nat.mod_lt _ (hn j)) = a' at hP' h2 hb'
    obtain rfl : a' = flipSide a := hτi (by rw [hτ, ← hb, hb'])
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one (hu a).1
      (show t ∈ Icc (u a 0) (u a 1) by rwa [(hu a).2.2.1, (hu a).2.2.2])
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    change P.pt (h (e.symm (e i)))⁻¹ (e.symm (e i)) ((S _).symm _) =
      _ • P.pt (h (e.symm (e j)))⁻¹ (e.symm (e j)) ((S _).symm _)
    simp only [e.symm_apply_apply, hlen, smul_pt]
    rw [← h1 s hs, ← hflip hP hP' s hs, ← h2 _ hs', Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply, P.pt_eq_of_isSide hP hP' hs, hb]
    congr 1
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hw hP hP', mul_inv_cancel_right]
  refine ⟨Iso.ofCellMaps f f' hf hf' (fun i z => ?_) (fun i' z => ?_), fun i k a hk => ?_⟩
  · simp [f, f', e.symm_apply_apply]
  · simp [f, f']
  · obtain ⟨k', -, hk', hs⟩ := hfind i k a hk
    refine ⟨k', hk', fun s hs' => ?_⟩
    rw [Iso.ofCellMaps_pt, one_smul]
    change Q.pt (h i) (e i) (S i _) = _
    rw [hs s hs', hlen]

/-- Compatible maps turning the polygons round. -/
private theorem isCompatible_mirror {Q : PolygonScheme ι α G}
    (hword : ∀ i, Q.word i = (P.word i).reverse)
    (hw : ∀ a, Q.weight a = P.weight a) :
    P.IsCompatible fun i => (⟨Q.pt 1 i, Q.continuous_pt 1 i⟩ : C(_, _)).comp
      (discMirror : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) := by
  refine isCompatible_of_sides _ id (fun _ => rfl) (fun _ => 1) (fun _ s => 1 - s)
    (fun _ s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) (fun _ _ _ _ _ _ _ s _ => rfl)
    (fun _ _ _ _ a _ _ => by simp [hw]) fun i j k l a hk _ => ?_
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  refine ⟨i, (P.word i).length - 1 - k, ?_, fun s _ => ?_⟩
  · rw [IsSide, hword, List.getElem?_reverse (by omega),
      show (P.word i).length - 1 - ((P.word i).length - 1 - k) = k by omega,
      List.getElem?_eq_getElem hlt]
    rfl
  · change Q.pt 1 i (discMirror _) = _
    rw [discMirror_polygonPoint_sub _ hlt, show (Q.word i).length = (P.word i).length by
      simpa using congrArg List.length (hword i)]

/-- Turning all polygons round gives an isomorphic scheme. -/
theorem exists_iso_reverse {Q : PolygonScheme ι α G} (hword : ∀ i, Q.word i = (P.word i).reverse)
    (hw : ∀ a, Q.weight a = P.weight a) :
    ∃ E : Iso P Q, ∀ i k, k < (P.word i).length →
      E.Carries i k i ((P.word i).length - 1 - k) 1 (fun s => 1 - s) := by
  have hf : P.IsCompatible _ := isCompatible_mirror (Q := Q) hword hw
  have hf' : Q.IsCompatible _ := isCompatible_mirror (Q := P)
    (fun i => by simp [hword]) fun a => (hw a).symm
  refine ⟨Iso.ofCellMaps _ _ hf hf' (fun i z => ?_) (fun i z => ?_), fun i k hk s hs => ?_⟩
  · simp
  · simp
  · rw [Iso.ofCellMaps_pt, one_smul]
    change Q.pt 1 i (discMirror _) = _
    rw [discMirror_polygonPoint_sub _ hk, hword, List.length_reverse]

/-- The number of parts before side `k` when every side is cut up. -/
private def partsBefore {γ δ : Type*} (F : γ → List δ) (l : List γ) (k : ℕ) : ℕ :=
  ((l.take k).flatMap F).length

private theorem getElem?_flatMap_partsBefore {γ δ : Type*} (F : γ → List δ) {l : List γ} {k : ℕ}
    {a : γ} (h : l[k]? = some a) {j : ℕ} (hj : j < (F a).length) :
    (l.flatMap F)[partsBefore F l k + j]? = (F a)[j]? := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  rw [List.flatMap_append, List.flatMap_cons]
  simp [partsBefore, List.getElem?_append_right, List.getElem?_append_left hj]

private theorem exists_partsBefore_add {γ δ : Type*} (F : γ → List δ) :
    ∀ (l : List γ) {m : ℕ}, m < (l.flatMap F).length →
      ∃ k a j, l[k]? = some a ∧ j < (F a).length ∧ partsBefore F l k + j = m
  | [], m, h => by simp at h
  | a :: l, m, h => by
    rcases lt_or_ge m (F a).length with hm | hm
    · exact ⟨0, a, m, rfl, hm, by simp [partsBefore]⟩
    · obtain ⟨k, b, j, hk, hj, e⟩ := exists_partsBefore_add F l (m := m - (F a).length)
        (by simp [List.flatMap_cons] at h ⊢; omega)
      exact ⟨k + 1, b, j, by simpa using hk, hj, by simp [partsBefore] at e ⊢; omega⟩

private theorem exists_part {L : ℕ} (hL : 0 < L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ j < L, ∃ t ∈ Icc (0 : ℝ) 1, s = ((j : ℝ) + t) / L := by
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · exact ⟨L - 1, by omega, 1, by simp, by
      rw [Nat.cast_sub hL, Nat.cast_one, sub_add_cancel, div_self hLR.ne']⟩
  · refine ⟨⌊s * L⌋₊, (Nat.floor_lt (mul_nonneg hs.1 hLR.le)).2 (by nlinarith),
      s * L - ⌊s * L⌋₊, ⟨?_, ?_⟩, by field_simp; ring⟩
    · linarith [Nat.floor_le (mul_nonneg hs.1 hLR.le)]
    · linarith [Nat.lt_floor_add_one (s * L)]

/-- Cutting every side into parts, backwards on the opposite side, gives an isomorphic scheme. -/
theorem exists_iso_subdivide {Q : PolygonScheme ι α' G} (F : α × Bool → List (α' × Bool))
    (hne : ∀ a, F a ≠ []) (hFflip : ∀ a, F (flipSide a) = (F a).reverse.map flipSide)
    (hnd : ∀ a, (F a).Nodup) (hdisj : ∀ a a' b, b ∈ F a → b ∈ F a' → a = a')
    (hne' : ∀ i, P.word i ≠ []) (hword : ∀ i, Q.word i = (P.word i).flatMap F)
    (hw : ∀ a, ∀ b ∈ F a, Q.weight b = P.weight a) :
    ∃ E : Iso P Q, ∀ i k a, P.IsSide i k a → ∀ (j : ℕ) b, (F a)[j]? = some b →
      ∃ k', Q.IsSide i k' b ∧ ∀ t ∈ Icc (0 : ℝ) 1, E.toHomeomorph
        (P.pt 1 i (polygonPoint (P.word i).length (k + (j + t) / (F a).length))) =
          Q.pt 1 i (polygonPoint (Q.word i).length (k' + t)) := by
  have hlen : ∀ a, 0 < (F a).length := fun a => List.length_pos_iff.2 (hne a)
  have hR : ∀ i, ∃ S : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      ∀ k a, P.IsSide i k a → ∀ j < (F a).length, ∀ t ∈ Icc (0 : ℝ) 1,
        S (polygonPoint (P.word i).length (k + (j + t) / (F a).length)) =
          polygonPoint (Q.word i).length ((partsBefore F (P.word i) k + j : ℕ) + t) := by
    intro i
    have hn : 0 < (P.word i).length := List.length_pos_iff.2 (hne' i)
    set m := (Q.word i).length with hm
    have hm0 : (0 : ℝ) < m := by
      obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil (hne' i)
      have := hlen a
      rw [hm, hword, e, List.flatMap_cons, List.length_append]
      exact_mod_cast Nat.add_pos_left this _
    have hsucc : ∀ k (hk : k < (P.word i).length), partsBefore F (P.word i) (k + 1) =
        partsBefore F (P.word i) k + (F (P.word i)[k]).length := fun k hk => by
      rw [partsBefore, ← List.take_concat_get' _ _ hk, List.flatMap_append, List.length_append]
      simp [partsBefore]
    obtain ⟨S, hS⟩ := exists_rimHomeomorph hn
      (fun k s => if hk : k < (P.word i).length then
        ((partsBefore F (P.word i) k : ℝ) + (F (P.word i)[k]).length * s) / m else 0)
      (fun k => (partsBefore F (P.word i) k : ℝ) / m) (fun k hk => by
        have hL : (0 : ℝ) < (F (P.word i)[k]).length := Nat.cast_pos.2 (hlen _)
        simp only [hk, ↓reduceDIte]
        refine ⟨by fun_prop, fun x _ y _ hxy => div_lt_div_of_pos_right
          (by linarith [mul_lt_mul_of_pos_left hxy hL]) hm0, by simp, ?_⟩
        rw [hsucc k hk, Nat.cast_add, mul_one])
      (by
        have : partsBefore F (P.word i) (P.word i).length = m := by simp [partsBefore, hm, hword]
        rw [this, div_self hm0.ne']
        simp [partsBefore])
    refine ⟨S, fun k a hk j hj t ht => ?_⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    have hL : (0 : ℝ) < (F (P.word i)[k]).length := Nat.cast_pos.2 (hlen _)
    have hjt : ((j : ℝ) + t) / (F (P.word i)[k]).length ∈ Icc (0 : ℝ) 1 := by
      have : (j : ℝ) + 1 ≤ (F (P.word i)[k]).length := by exact_mod_cast hj
      exact ⟨div_nonneg (add_nonneg j.cast_nonneg ht.1) hL.le,
        (div_le_one hL).2 (by linarith [ht.2])⟩
    rw [hS k hlt _ hjt, dif_pos hlt, ← polygonPoint_eq_rimTurnPoint]
    congr 1
    push_cast
    field_simp
    ring
  choose S hS using hR
  let f : ι → C(closedBall (0 : ℂ) 1, Q.Realisation) := fun i =>
    ⟨fun z => Q.pt 1 i (S i z), (Q.continuous_pt _ _).comp (S i).continuous⟩
  let f' : ι → C(closedBall (0 : ℂ) 1, P.Realisation) := fun i =>
    ⟨fun z => P.pt 1 i ((S i).symm z), (P.continuous_pt _ _).comp (S i).symm.continuous⟩
  have hside : ∀ {i k a j b}, P.IsSide i k a → (F a)[j]? = some b →
      Q.IsSide i (partsBefore F (P.word i) k + j) b := fun {i k a j b} hk hj => by
    rw [IsSide, hword, getElem?_flatMap_partsBefore F hk (List.getElem?_eq_some_iff.1 hj).1, hj]
  have hrev : ∀ {a j b}, (F a)[j]? = some b →
      (F (flipSide a))[(F a).length - 1 - j]? = some (flipSide b) := fun {a j b} h => by
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
    rw [hFflip, List.getElem?_map, List.getElem?_reverse (by omega),
      show (F a).length - 1 - ((F a).length - 1 - j) = j by omega, List.getElem?_eq_getElem hj]
    rfl
  have hback : ∀ {a j}, j < (F a).length → ∀ t : ℝ,
      (((F a).length - 1 - j : ℕ) + (1 - t)) / ((F (flipSide a)).length : ℝ) =
        1 - ((j : ℝ) + t) / (F a).length := fun {a j} hj t => by
    have hL : (0 : ℝ) < (F a).length := Nat.cast_pos.2 (hlen a)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (hlen a), hFflip, List.length_map,
      List.length_reverse, eq_comm, one_sub_div hL.ne']
    congr 1
    push_cast
    ring
  have hf : P.IsCompatible f := by
    intro i i' k k' a s hk hk' hs
    obtain ⟨j, hj, t, ht, rfl⟩ := exists_part (hlen a) hs
    have hb := List.getElem?_eq_getElem hj
    have hflen : (F (flipSide a)).length = (F a).length := by simp [hFflip]
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change Q.pt 1 i (S i _) = _ • Q.pt 1 i' (S i' _)
    rw [← hback hj, hS i k a hk j hj t ht, hS i' k' _ hk' _ (by omega) _ ht',
      Q.pt_eq_of_isSide (hside hk hb) (hside hk' (hrev hb)) ht, smul_pt,
      hw a _ (List.getElem_mem hj)]
    simp
  have hf' : Q.IsCompatible f' := by
    intro i i' m m' b t hk hk' ht
    have hm := hk.lt
    have hm' := hk'.lt
    rw [hword] at hm hm'
    obtain ⟨k, a, j, ha, hj, rfl⟩ := exists_partsBefore_add F _ hm
    obtain ⟨k', a', j', ha', hj', rfl⟩ := exists_partsBefore_add F _ hm'
    have hb := List.getElem?_eq_getElem hj
    have hb' := List.getElem?_eq_getElem hj'
    have e := Option.some.inj (hk.symm.trans (hside ha hb))
    have e' := Option.some.inj (hk'.symm.trans (hside ha' hb'))
    obtain rfl : a' = flipSide a := hdisj _ _ (flipSide b) (e' ▸ List.getElem_mem hj') (by
      rw [hFflip]
      exact List.mem_map_of_mem (List.mem_reverse.2 (e ▸ List.getElem_mem hj)))
    have hflen : (F (flipSide a)).length = (F a).length := by simp [hFflip]
    obtain rfl : j' = (F a).length - 1 - j := by
      refine ((hnd (flipSide a)).getElem_inj_iff (hi := hj') (hj := by omega)).1
        (Option.some.inj ?_)
      rw [← e', e]
      exact (hrev hb).symm.trans (List.getElem?_eq_getElem _)
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change P.pt 1 i ((S i).symm _) = _ • P.pt 1 i' ((S i').symm _)
    rw [← hS i k a ha j hj t ht, ← hS i' k' _ ha' _ (by omega) _ ht', hback hj,
      Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      hw a b (e ▸ List.getElem_mem hj), smul_pt, mul_one,
      P.pt_eq_of_isSide ha ha' ⟨by positivity [ht.1], ?_⟩, one_mul]
    have : (j : ℝ) + 1 ≤ (F a).length := by exact_mod_cast hj
    exact (div_le_one (by linarith [ht.1])).2 (by linarith [ht.2])
  refine ⟨Iso.ofCellMaps f f' hf hf' (fun i z => ?_) (fun i z => ?_),
    fun i k a hk j b hj => ⟨_, hside hk hj, fun t ht => ?_⟩⟩
  · simp [f, f']
  · simp [f, f']
  · rw [Iso.ofCellMaps_pt, one_smul]
    exact congrArg (Q.pt 1 i) (hS i k a hk j (List.getElem?_eq_some_iff.1 hj).1 t ht)

end PolygonScheme

end Canon
