import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# One polygon with separated glued sides

A scheme of one polygon is separated when no side occurs twice and two sides that follow one
another are never both glued. Then at most two points of the discs of the sheets give one point
of the realisation, the projection of the discs is closed, and the realisation is Hausdorff.

## Main results

* `Canon.PolygonScheme.IsSeparated.pt_eq_pt_iff`
* `Canon.PolygonScheme.IsSeparated.exists_isOpen_fibre`
* `Canon.PolygonScheme.IsSeparated.t2Space`
* `Canon.PolygonScheme.IsSeparated.isClosedEmbedding_pt`
-/

noncomputable section

open Set Metric Topology
open scoped Real

namespace Canon

/-- Rim points agree exactly when their parameters differ by a multiple of the number of sides. -/
theorem polygonPoint_eq_polygonPoint_iff {n : ℕ} (hn : n ≠ 0) {t t' : ℝ} :
    polygonPoint n t = polygonPoint n t' ↔ ∃ m : ℤ, t = t' + m * n := by
  rw [polygonPoint, polygonPoint, Subtype.mk.injEq, Circle.coe_inj, Circle.exp_eq_exp]
  refine exists_congr fun m => ?_
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  constructor <;> intro h
  · field_simp at h
    linarith
  · rw [h]
    field_simp

namespace PolygonScheme

variable {α G : Type*} [Group G] {P : PolygonScheme Unit α G}

/-- A scheme of one polygon with no side twice, at least two sides, and no two glued sides one
after the other. -/
structure IsSeparated (P : PolygonScheme Unit α G) : Prop where
  nodup : (P.word ()).Nodup
  two_le : 2 ≤ (P.word ()).length
  separated : ∀ ⦃k a b⦄, P.IsSide () k a → P.IsSide () ((k + 1) % (P.word ()).length) b →
    flipSide a ∈ P.word () → flipSide b ∉ P.word ()

omit [Group G] in
theorem IsSide.lt_length {k : ℕ} {a : α × Bool} (h : P.IsSide () k a) :
    k < (P.word ()).length :=
  (List.getElem?_eq_some_iff.1 h).choose

omit [Group G] in
theorem IsSide.mem {k : ℕ} {a : α × Bool} (h : P.IsSide () k a) : a ∈ P.word () :=
  List.mem_of_getElem? h

/-- The gluing relation is symmetric. -/
theorem Glue.symm {x y : Σ _ : G × Unit, closedBall (0 : ℂ) 1} (h : P.Glue x y) : P.Glue y x := by
  obtain ⟨g, i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := h
  refine ⟨g * P.weight a, j, i, l, k, flipSide a, 1 - s, hl, by rwa [flipSide_flipSide],
    ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl, ?_⟩
  rw [weight_flipSide, mul_inv_cancel_right, sub_sub_cancel]

/-- The discs of the sheets over the realisation. -/
def disc (P : PolygonScheme Unit α G) (x : Σ _ : G × Unit, closedBall (0 : ℂ) 1) :
    P.Realisation :=
  P.pt x.1.1 x.1.2 x.2

theorem continuous_disc : Continuous P.disc :=
  continuous_sigma fun x => P.continuous_pt x.1 x.2

theorem surjective_disc : Function.Surjective P.disc := fun x =>
  let ⟨g, i, z, h⟩ := P.exists_pt_eq x
  ⟨⟨(g, i), z⟩, h⟩

theorem isQuotientMap_disc : IsQuotientMap P.disc :=
  isQuotientMap_quot_mk

namespace IsSeparated

omit [Group G] in
theorem eq_of_isSide (hP : P.IsSeparated) {k l : ℕ} {a : α × Bool} (hk : P.IsSide () k a)
    (hl : P.IsSide () l a) : k = l :=
  (List.getElem?_inj hk.lt_length hP.nodup).1 (hk.trans hl.symm)

omit [Group G] in
/-- A point of the rim lies on one glued side at most. -/
theorem side_eq (hP : P.IsSeparated) {k k' : ℕ} {a a' : α × Bool} (hk : P.IsSide () k a)
    (hk' : P.IsSide () k' a') (ha : flipSide a ∈ P.word ()) (ha' : flipSide a' ∈ P.word ())
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : polygonPoint (P.word ()).length (k + s) = polygonPoint (P.word ()).length (k' + s')) :
    k = k' ∧ a = a' ∧ s = s' := by
  set n := (P.word ()).length
  have hn : 2 ≤ n := hP.two_le
  have hkn : k < n := hk.lt_length
  have hkn' : k' < n := hk'.lt_length
  obtain ⟨m, hm⟩ := (polygonPoint_eq_polygonPoint_iff (by omega)).1 h
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (k : ℤ) - k' - m * n := ⟨_, rfl⟩
  have hcs : (c : ℝ) = s' - s := by
    rw [hc]
    push_cast
    linarith
  have hc1 : c ≤ 1 := by exact_mod_cast (show (c : ℝ) ≤ ((1 : ℤ) : ℝ) by
    push_cast; linarith [hs.1, hs'.2])
  have hc0 : -1 ≤ c := by exact_mod_cast (show ((-1 : ℤ) : ℝ) ≤ (c : ℝ) by
    push_cast; linarith [hs.2, hs'.1])
  have hmod : ∀ {u v : ℕ}, v < n → (∃ q : ℤ, (u : ℤ) = v + q * n) → u % n = v := by
    rintro u v hv ⟨q, hq⟩
    have : ((u % n : ℕ) : ℤ) = v := by
      push_cast
      rw [hq, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    exact_mod_cast this
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = -1) with rfl | rfl | rfl
  · have hkk : k = k' := by
      have := hmod hkn' ⟨m, (by omega : (k : ℤ) = k' + m * n)⟩
      rwa [Nat.mod_eq_of_lt hkn] at this
    subst hkk
    have hs0 : s = s' := by simp at hcs; linarith
    exact ⟨rfl, Option.some_injective _ (hk.symm.trans hk'), hs0⟩
  · have e : (k' + 1) % n = k := hmod hkn ⟨-m, by push_cast; linarith⟩
    exact absurd ha (hP.separated hk' (show P.IsSide () ((k' + 1) % n) a by rw [e]; exact hk) ha')
  · have e : (k + 1) % n = k' := hmod hkn' ⟨m, by push_cast; linarith⟩
    exact absurd ha' (hP.separated hk (show P.IsSide () ((k + 1) % n) a' by rw [e]; exact hk') ha)

/-- A point is glued to one point at most. -/
theorem glue_unique (hP : P.IsSeparated) {x y y' : Σ _ : G × Unit, closedBall (0 : ℂ) 1}
    (h : P.Glue x y) (h' : P.Glue x y') : y = y' := by
  obtain ⟨g, ⟨⟩, ⟨⟩, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := h
  obtain ⟨g', ⟨⟩, ⟨⟩, k', l', a', s', hk', hl', hs', hx, rfl⟩ := h'
  obtain rfl : g = g' := congrArg (fun p => p.1.1) hx
  obtain ⟨rfl, rfl, rfl⟩ := hP.side_eq hk hk' hl.mem hl'.mem hs hs' (congrArg (fun p => p.2) hx)
  rw [hP.eq_of_isSide hl hl']

/-- Glued points are at different places of the polygon. -/
theorem ne_of_glue (hP : P.IsSeparated) {x y : Σ _ : G × Unit, closedBall (0 : ℂ) 1}
    (h : P.Glue x y) : x.2 ≠ y.2 := by
  obtain ⟨g, ⟨⟩, ⟨⟩, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := h
  intro e
  have hl' : flipSide (flipSide a) ∈ P.word () := by rw [flipSide_flipSide]; exact hk.mem
  have := (hP.side_eq hk hl hl.mem hl' hs ⟨by linarith [hs.2], by linarith [hs.1]⟩ e).2.1
  simp [flipSide, Prod.ext_iff] at this

theorem disc_eq_disc_iff (hP : P.IsSeparated) {x y : Σ _ : G × Unit, closedBall (0 : ℂ) 1} :
    P.disc x = P.disc y ↔ x = y ∨ P.Glue x y := by
  have key : ∀ {a b}, Relation.EqvGen P.Glue a b → a = b ∨ P.Glue a b := fun h => by
    induction h with
    | rel a b hab => exact Or.inr hab
    | refl => exact Or.inl rfl
    | symm a b _ ih => exact ih.imp Eq.symm Glue.symm
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      rcases ih₂ with rfl | h₂
      exacts [Or.inr h₁, Or.inl (hP.glue_unique h₁.symm h₂)]
  refine ⟨fun h => key (Quot.eqvGen_exact h), fun h => ?_⟩
  · rcases h with rfl | h
    exacts [rfl, Quot.sound h]

/-- Two points of sheets give one point of the realisation exactly when they are equal or glued. -/
theorem pt_eq_pt_iff (hP : P.IsSeparated) {g h : G} {z z' : closedBall (0 : ℂ) 1} :
    P.pt g () z = P.pt h () z' ↔ (g = h ∧ z = z') ∨ P.Glue ⟨(g, ()), z⟩ ⟨(h, ()), z'⟩ := by
  refine Iff.trans (hP.disc_eq_disc_iff (x := ⟨(g, ()), z⟩) (y := ⟨(h, ()), z'⟩)) ?_
  simp

/-- The points over a point of the realisation are at different places of the polygon. -/
theorem injOn_snd_fibre (hP : P.IsSeparated) (x : P.Realisation) :
    InjOn Sigma.snd {p | P.disc p = x} := fun p hp q hq e => by
  rcases hP.disc_eq_disc_iff.1 (hp.trans hq.symm) with h | h
  exacts [h, absurd e (hP.ne_of_glue h)]

/-- Only finitely many points lie over a point of the realisation. -/
theorem finite_fibre (hP : P.IsSeparated) (x : P.Realisation) : {p | P.disc p = x}.Finite := by
  rcases eq_empty_or_nonempty {p | P.disc p = x} with h | ⟨p, hp⟩
  · rw [h]; exact finite_empty
  have hsub : {q | P.Glue p q}.Subsingleton := fun a ha b hb => hP.glue_unique ha hb
  refine (hsub.finite.insert p).subset fun q hq => ?_
  rcases hP.disc_eq_disc_iff.1 (hp.trans (Eq.symm hq)) with rfl | h
  exacts [mem_insert _ _, mem_insert_of_mem _ h]

/-- The discs project to a closed map. -/
theorem isClosedMap_disc (hP : P.IsSeparated) : IsClosedMap P.disc := by
  intro C hC
  rw [← isQuotientMap_disc.isClosed_preimage, isClosed_sigma_iff]
  rintro ⟨g, ⟨⟩⟩
  let n := (P.word ()).length
  let w : Fin n → α × Bool := fun k => (P.word ())[k]
  let A : {p : Fin n × Fin n // w p.2 = flipSide (w p.1)} → Set (closedBall (0 : ℂ) 1) := fun p =>
    (fun s : ℝ => polygonPoint n (p.1.1 + s)) '' (Icc 0 1 ∩ {s : ℝ |
      (⟨(g * P.weight (w p.1.1), ()), polygonPoint n (p.1.2 + (1 - s))⟩ :
        Σ _ : G × Unit, closedBall (0 : ℂ) 1) ∈ C})
  have hA : ∀ p, IsClosed (A p) := fun p => by
    refine ((isCompact_Icc.inter_right (hC.preimage ?_)).image ?_).isClosed
    · exact continuous_sigmaMk.comp ((continuous_polygonPoint n).comp (by fun_prop))
    · exact (continuous_polygonPoint n).comp (by fun_prop)
  suffices Sigma.mk (g, ()) ⁻¹' (P.disc ⁻¹' (P.disc '' C)) = Sigma.mk (g, ()) ⁻¹' C ∪ ⋃ p, A p by
    rw [this]
    exact (hC.preimage continuous_sigmaMk).union (isClosed_iUnion_of_finite hA)
  ext z
  simp only [mem_preimage, mem_image, mem_union, mem_iUnion, A, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, e⟩
    rcases hP.disc_eq_disc_iff.1 e.symm with rfl | h
    · exact Or.inl hy
    obtain ⟨g', ⟨⟩, ⟨⟩, k, l, a, s, hk, hl, hs, hx, rfl⟩ := h
    obtain rfl : g = g' := congrArg (fun p => p.1.1) hx
    obtain rfl : z = _ := congrArg (fun p => p.2) hx
    have hwk : w ⟨k, hk.lt_length⟩ = a := (List.getElem?_eq_some_iff.1 hk).2
    have hwl : w ⟨l, hl.lt_length⟩ = flipSide a := (List.getElem?_eq_some_iff.1 hl).2
    exact Or.inr ⟨⟨(⟨k, hk.lt_length⟩, ⟨l, hl.lt_length⟩), by rw [hwl, hwk]⟩, s,
      ⟨hs, by simpa only [hwk] using hy⟩, rfl⟩
  · rintro (hz | ⟨⟨⟨k, l⟩, hkl⟩, s, ⟨hs, hy⟩, rfl⟩)
    · exact ⟨_, hz, rfl⟩
    refine ⟨_, hy, (P.pt_eq_of_isSide (i := ()) (j := ()) (List.getElem?_eq_getElem k.2) ?_ hs
      g).symm⟩
    exact (List.getElem?_eq_getElem l.2).trans (congrArg some hkl)

/-- An open set about the points over `x` contains all points over some open set about `x`. -/
theorem exists_isOpen_fibre (hP : P.IsSeparated) {x : P.Realisation}
    {W : Set (Σ _ : G × Unit, closedBall (0 : ℂ) 1)} (hW : IsOpen W)
    (h : {p | P.disc p = x} ⊆ W) : ∃ U, IsOpen U ∧ x ∈ U ∧ P.disc ⁻¹' U ⊆ W :=
  ⟨(P.disc '' Wᶜ)ᶜ, (hP.isClosedMap_disc _ hW.isClosed_compl).isOpen_compl,
    fun ⟨_, hp, e⟩ => hp (h e), fun _ hp => by_contra fun hpW => hp ⟨_, hpW, rfl⟩⟩

/-- The realisation is Hausdorff. -/
theorem t2Space (hP : P.IsSeparated) : T2Space P.Realisation := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨W, W', hW, hW', hxW, hyW, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (hP.finite_fibre x).isCompact (hP.finite_fibre y).isCompact
    (disjoint_left.2 fun p hp hp' => hxy (hp.symm.trans hp'))
  obtain ⟨U, hU, hxU, hUW⟩ := hP.exists_isOpen_fibre hW hxW
  obtain ⟨V, hV, hyV, hVW⟩ := hP.exists_isOpen_fibre hW' hyW
  refine ⟨U, V, hU, hV, hxU, hyV, disjoint_left.2 fun u hu hu' => ?_⟩
  obtain ⟨p, rfl⟩ := surjective_disc u
  exact disjoint_left.1 hd (hUW hu) (hVW hu')

omit [Group G] in
theorem unshift (hP : P.IsSeparated) : P.unshift.IsSeparated :=
  ⟨hP.nodup, hP.two_le, hP.separated⟩

/-- A sheet is embedded when no side is glued to a side of the same sheet. -/
theorem injective_pt (hP : P.IsSeparated)
    (hw : ∀ a ∈ P.word (), flipSide a ∈ P.word () → P.weight a ≠ 1) (g : G) :
    Function.Injective (P.pt g ()) := by
  intro z z' h
  rcases hP.pt_eq_pt_iff.1 h with ⟨-, h⟩ | ⟨g', ⟨⟩, ⟨⟩, k, l, a, s, hk, hl, hs, hx, hy⟩
  · exact h
  · have e₁ : g = g' := congrArg (fun p => p.1.1) hx
    have e₂ : g = g' * P.weight a := congrArg (fun p => p.1.1) hy
    exact absurd (mul_eq_left.1 (e₂.symm.trans e₁)) (hw a hk.mem hl.mem)

/-- An embedded sheet is closed. -/
theorem isClosedEmbedding_pt (hP : P.IsSeparated)
    (hw : ∀ a ∈ P.word (), flipSide a ∈ P.word () → P.weight a ≠ 1) (g : G) :
    IsClosedEmbedding (P.pt g ()) := by
  have := hP.t2Space
  exact (P.continuous_pt g ()).isClosedEmbedding (hP.injective_pt hw g)

end IsSeparated

end PolygonScheme

end Canon
