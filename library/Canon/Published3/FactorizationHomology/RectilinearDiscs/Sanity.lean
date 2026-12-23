import Canon.Published3.FactorizationHomology.RectilinearDiscs

/-!
# Tests for rectilinear embeddings as framed embeddings

* `index_map`, `map_points`: the functor keeps the discs and their maps, and adds a homotopy.
* `path_add`: the homotopy is a one-parameter group of matrices.
* `faithful`, `not_full`: a framed embedding comes from at most one rectilinear embedding, and not
  every framed embedding does.
-/

namespace Published3.RectilinearDiscsSanity

open CategoryTheory FactorizationHomology InfinityCat
open scoped unitInterval

variable {n : ℕ}

/-- The functor keeps the map of pointed sets of a morphism. -/
theorem index_map {X Y : LittleDiscs n} (f : X ⟶ Y) :
    FrFam.Hom.index ((rectilinearToFramed.{0} n).map f) = OperadicNerve.Fam.Hom.index f := by
  funext i
  change (framedSlot (f.1 i)).index = Sum.elim _ _ (f.1 i)
  rcases f.1 i with c | ⟨j, d⟩ <;> rfl

/-- A rectilinear embedding of discs, seen as a framed embedding, has the same map. -/
theorem map_points {X Y : LittleDiscs n} (f : X ⟶ Y) (i : Fin X.1) (j : Fin Y.1)
    (d : X.2 i ⟶ Y.2 j) (hd : f.1 i = Sum.inr ⟨j, d⟩) :
    ∃ e, ((rectilinearToFramed.{0} n).map f).1 i = Sum.inr ⟨j, e⟩ ∧
      ∀ (p : (openDisc n).support) (v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
        p.1.2 = v.1.ofLp → (e.map p).1.2 = ((UnitDisc.points n).map d v).1.ofLp :=
  ⟨framedRectilinear d, congrArg framedSlot.{0} hd, fun _ _ h => congrArg (d.radius • · + _) h⟩

/-- The homotopies of framings are one-parameter groups of matrices. -/
theorem path_add {X Y : LittleDiscs n} (f : X ⟶ Y) (i : Fin X.1) (j : Fin Y.1)
    (e : Emb1 (Sum.inr (openDisc n)) (Sum.inr (openDisc n)))
    (he : ((rectilinearToFramed.{0} n).map f).1 i = Sum.inr ⟨j, e⟩) (p : (openDisc n).support)
    (s t u : I) (h : (s + t : ℝ) = u) : e.path (p, u) = e.path (p, s) * e.path (p, t) := by
  obtain ⟨d, -, rfl⟩ := exists_eq_of_framedSlot_eq he
  refine Units.ext (ContinuousLinearMap.ext fun v => ?_)
  change d.radius ^ (u : ℝ) • v = d.radius ^ (s : ℝ) • d.radius ^ (t : ℝ) • v
  rw [← h, Real.rpow_add d.radius_pos, mul_smul]

/-- The centre of the disc. -/
def origin (n : ℕ) : (openDisc n).support :=
  ⟨0, (FramedManifold.mem_support_restrict_iff _ _ _).2 ⟨FrGraph.mem_support_lin_iff.2 rfl, by
    change ‖WithLp.toLp 2 (0 : Fin n → ℝ)‖ < 1
    rw [WithLp.toLp_zero, norm_zero]
    exact one_pos⟩⟩

theorem framedRectilinear_injective {X Y : UnitDisc n} :
    Function.Injective (framedRectilinear : (X ⟶ Y) → _) := by
  intro d d' h
  have hr : d.radius = d'.radius := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with h0 | h0
    · rw [d.radius_eq_one h0, d'.radius_eq_one h0]
    · obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
      have h1 : d.radius ^ ((1 : I) : ℝ) • v.ofLp = d'.radius ^ ((1 : I) : ℝ) • v.ofLp :=
        congrArg (fun e : Emb1 (Sum.inr (openDisc n)) (Sum.inr (openDisc n)) =>
          (e.path (origin n, 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v.ofLp) h
      rw [Set.Icc.coe_one, Real.rpow_one, Real.rpow_one] at h1
      exact smul_left_injective ℝ (fun h => hv (congrArg (WithLp.toLp 2) h)) h1
  have hc : d.radius • (0 : Fin n → ℝ) + d.centre.ofLp =
      d'.radius • (0 : Fin n → ℝ) + d'.centre.ofLp :=
    congrArg (fun e : Emb1 (Sum.inr (openDisc n)) (Sum.inr (openDisc n)) =>
      (e.map (origin n)).1.2) h
  rw [smul_zero, zero_add, smul_zero, zero_add] at hc
  exact _root_.Operad.LittleDisk.ext hr (congrArg (WithLp.toLp 2) hc)

/-- A framed embedding comes from at most one rectilinear embedding. -/
theorem faithful (n : ℕ) : (rectilinearToFramed.{0} n).Faithful := by
  refine ⟨fun {X Y f g} h => Subtype.ext (funext fun i => ?_)⟩
  have hi : framedSlot.{0} (f.1 i) = framedSlot.{0} (g.1 i) := congrFun (congrArg Subtype.val h) i
  rcases hg : g.1 i with c | ⟨j, d⟩
  · rw [hg] at hi
    rcases hf : f.1 i with c' | ⟨j', d'⟩
    · rfl
    · rw [hf] at hi
      exact (Sum.inr_ne_inl hi).elim
  · rw [hg] at hi
    obtain ⟨d', hf, hd⟩ := exists_eq_of_framedSlot_eq hi
    rw [hf, framedRectilinear_injective hd]
    rfl

/-- The identity of the disc with a homotopy of framings that is not constant. -/
noncomputable def loop (n : ℕ) : Emb1 (Sum.inr (openDisc n) : Piece n) (Sum.inr (openDisc n)) :=
  ⟨(ContinuousMap.id _, ⟨fun q => scalarPower n two_pos (q.2 * (1 - q.2)),
    continuous_scalarPower continuous_const (by fun_prop) fun _ => two_pos⟩), by
    have h (t : ℝ) (ht : t = 0) : scalarPower n two_pos t = 1 := by
      rw [ht]
      exact Units.ext (ContinuousLinearMap.ext fun v =>
        (congrArg (· • v) (Real.rpow_zero 2)).trans (one_smul ℝ v))
    refine ⟨Topology.IsOpenEmbedding.id, fun p => h _ (by simp), fun r U f g _ hf hg =>
      ⟨r, f, hf, fun y => ⟨hg y, fun v w hw => ?_⟩⟩⟩
    change (_, _, (scalarPower n two_pos (((1 : I) : ℝ) * (1 - ((1 : I) : ℝ))) :
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w) ∈ _
    rw [h _ (by simp)]
    exact hw⟩

/-- For `n ≥ 1` not every framed embedding of discs comes from a rectilinear embedding. -/
theorem not_full (n : ℕ) : ¬ (rectilinearToFramed.{0} (n + 1)).Full := by
  intro h
  let X : LittleDiscs (n + 1) := ⟨1, fun _ => PUnit.unit⟩
  let g : discFamily.{0} (n + 1) 1 ⟶ discFamily.{0} (n + 1) 1 :=
    ⟨fun i => Sum.inr ⟨i, loop (n + 1)⟩, fun _ _ _ _ _ h => absurd (Subsingleton.elim _ _) h⟩
  obtain ⟨f, hf⟩ := h.map_surjective (X := X) (Y := X) g
  obtain ⟨d, -, hd⟩ := exists_eq_of_framedSlot_eq (congrFun (congrArg Subtype.val hf) (0 : Fin 1))
  have key (t : I) : d.radius ^ (t : ℝ) = 2 ^ ((t : ℝ) * (1 - t)) := by
    have h1 : d.radius ^ (t : ℝ) • (1 : Fin (n + 1) → ℝ) = (2 : ℝ) ^ ((t : ℝ) * (1 - t)) • 1 :=
      congrArg (fun e : Emb1 (Sum.inr (openDisc (n + 1))) (Sum.inr (openDisc (n + 1))) =>
        (e.path (origin (n + 1), t) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) 1) hd
    simpa using congrFun h1 0
  have h1 : d.radius = 1 := by simpa using key 1
  have h2 := key ⟨1 / 2, by norm_num, by norm_num⟩
  rw [h1, Real.one_rpow] at h2
  exact (Real.one_lt_rpow one_lt_two (by norm_num)).ne h2

end Published3.RectilinearDiscsSanity
