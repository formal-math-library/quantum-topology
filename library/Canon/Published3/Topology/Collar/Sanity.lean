import Canon.Lemmas.Links3.Topology.ClosedCollar
import Canon.Published3.Topology.Collar

/-!
# Tests for collars
-/

namespace Published3.CollarSanity

open Set Topology

variable {M : Type*} [TopologicalSpace M] {B : Set M} {r : ℝ}

/-- The image of a collar is a neighbourhood of the subset. -/
theorem range_mem_nhdsSet (Φ : Collar B r) : range Φ.toFun ∈ 𝓝ˢ B :=
  Φ.isOpenEmbedding.isOpen_range.mem_nhdsSet.2 fun x hx => ⟨_, Φ.apply_zero ⟨x, hx⟩⟩

/-- The points of a collar that lie in the subset are those of height zero. -/
theorem apply_mem_iff (Φ : Collar B r) (x : B) (s : Ico 0 r) :
    Φ.toFun (x, s) ∈ B ↔ (s : ℝ) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := Φ.isOpenEmbedding.injective (Φ.apply_zero ⟨_, h⟩)
    exact (congrArg (fun p : B × Ico 0 r => (p.2 : ℝ)) this).symm
  · obtain rfl : s = ⟨0, le_rfl, Φ.pos⟩ := Subtype.ext h
    exact (Φ.apply_zero x).symm ▸ x.2

/-- The source's form of a collar. On a shorter closed interval a collar is an embedding that is the
inclusion at height zero, meets the subset only there, and has a neighbourhood of it as image. -/
theorem closed_collar (Φ : Collar B r) {s : ℝ} (hs : 0 < s) (hr : s < r) :
    ∃ Ψ : B × Icc 0 s → M, IsEmbedding Ψ ∧ (∀ x, Ψ (x, ⟨0, le_rfl, hs.le⟩) = x) ∧
      Ψ ⁻¹' B = {p | (p.2 : ℝ) = 0} ∧ range Ψ ∈ 𝓝ˢ B := by
  let i : Icc 0 s → Ico 0 r := inclusion fun t ht => ⟨ht.1, ht.2.trans_lt hr⟩
  refine ⟨Φ.toFun ∘ Prod.map id i, Φ.isOpenEmbedding.isEmbedding.comp
    (.prodMap .id (.inclusion _)), Φ.apply_zero, ?_, ?_⟩
  · ext p
    exact apply_mem_iff Φ _ _
  · refine Filter.mem_of_superset ((Φ.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop :
      Continuous fun p : B × Ico 0 r => (p.2 : ℝ)) continuous_const)).mem_nhdsSet.2 fun x hx =>
      ⟨_, (hs : (0 : ℝ) < s), Φ.apply_zero ⟨x, hx⟩⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨p.2, p.2.2.1, le_of_lt hp⟩), rfl⟩

/-- The homeomorphism onto the image is the collar. -/
theorem homeomorph_apply (Φ : Collar B r) (p : B × Ico 0 r) : (Φ.homeomorph p : M) = Φ.toFun p :=
  rfl

/-- Example. The end `X × {0}` of the half-open cylinder `X × [0, ∞)`, such as the boundary line of
a half plane, has the collar `((x, 0), s) ↦ (x, s)` of any width. -/
theorem exists_collar_cylinder {X : Type*} [TopologicalSpace X] (hr : 0 < r) :
    ∃ Φ : Collar {p : X × Ici (0 : ℝ) | (p.2 : ℝ) = 0} r, ∀ p s,
      (Φ.toFun (p, s)).1 = p.1.1 ∧ ((Φ.toFun (p, s)).2 : ℝ) = s := by
  let e : {p : X × Ici (0 : ℝ) | (p.2 : ℝ) = 0} × Ico 0 r ≃ₜ
      {p : X × Ici (0 : ℝ) | (p.2 : ℝ) < r} :=
    { toFun p := ⟨(p.1.1.1, ⟨p.2, p.2.2.1⟩), p.2.2.2⟩
      invFun p := (⟨(p.1.1, ⟨0, self_mem_Ici⟩), rfl⟩, ⟨p.1.2, p.1.2.2, p.2⟩)
      left_inv p := Prod.ext (Subtype.ext (Prod.ext rfl (Subtype.ext p.1.2.symm))) rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨{
    toFun p := (e p).1
    pos := hr
    isOpenEmbedding := (isOpen_lt (by fun_prop) continuous_const).isOpenEmbedding_subtypeVal.comp
      e.isOpenEmbedding
    apply_zero p := Prod.ext rfl (Subtype.ext p.2.symm) }, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Non-example. A point of the line has no collar, since it has neighbours on both sides. -/
theorem isEmpty_collar_point (a : ℝ) : IsEmpty (Collar {a} r) := by
  refine ⟨fun Φ => ?_⟩
  have hc : IsPreconnected ((fun s => Φ.toFun (⟨a, rfl⟩, s)) '' {s : Ico 0 r | 0 < (s : ℝ)}) := by
    refine IsPreconnected.image (IsInducing.subtypeVal.isPreconnected_image.1 ?_) _
      (Φ.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
    convert isPreconnected_Ioo (a := (0 : ℝ)) (b := r)
    ext s
    exact ⟨fun ⟨t, ht, h⟩ => h ▸ ⟨ht, t.2.2⟩, fun h => ⟨⟨s, h.1.le, h.2⟩, h.1, rfl⟩⟩
  have hmem (y : ℝ) (hy : y ∈ range Φ.toFun) (hya : y ≠ a) :
      y ∈ (fun s => Φ.toFun (⟨a, rfl⟩, s)) '' {s : Ico 0 r | 0 < (s : ℝ)} := by
    obtain ⟨⟨⟨b, hb⟩, s⟩, rfl⟩ := hy
    obtain rfl : b = a := hb
    exact ⟨s, lt_of_le_of_ne s.2.1 fun h => hya ((apply_mem_iff Φ _ s).2 h.symm), rfl⟩
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (mem_nhdsSet_iff_forall.1 (range_mem_nhdsSet Φ) a rfl)
  have hball (t : ℝ) (ht : |t| < ε) : a + t ∈ range Φ.toFun :=
    h (by rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left])
  obtain ⟨s, hs, hsa⟩ := hc.ordConnected.out
    (hmem (a + -(ε / 2)) (hball _ (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith))
      (by linarith [half_pos hε] : a + -(ε / 2) < a).ne)
    (hmem (a + ε / 2) (hball _ (by rw [abs_of_pos (half_pos hε)]; linarith))
      (by linarith [half_pos hε] : a < a + ε / 2).ne')
    (⟨by linarith, by linarith⟩ : a ∈ Icc _ _)
  exact hs.ne' ((apply_mem_iff Φ _ s).1 hsa)

/-- A set has a collar exactly if it has one that is parametrised by a closed interval. -/
theorem exists_isCollar_iff :
    (∃ c, Published2.HalfCollar.IsCollar B c) ↔ ∃ r, Nonempty (Collar B r) :=
  Published3.exists_isCollar_iff

/-- A collar that is parametrised by a closed interval, without its last level, is a collar. -/
theorem exists_collar_of_isCollar {c : B × unitInterval → M}
    (hc : Published2.HalfCollar.IsCollar B c) :
    ∃ Φ : Collar B 1, ∀ x (t : Ico (0 : ℝ) 1), Φ.toFun (x, t) = c (x, ⟨t, t.2.1, t.2.2.le⟩) :=
  Published3.exists_collar_of_isCollar hc

end Published3.CollarSanity
