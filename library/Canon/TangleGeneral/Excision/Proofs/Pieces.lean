import Canon.CobordismLow.Structured.Proofs.Cuts.Valid
import Canon.TangleGeneral.Excision.Proofs.CutModel

/-!
# Pieces of families in a cut model

A family is a piece of another one from the direction `i` on, over a map of parameters, when it
is that family cut down to a smaller box, and in the directions before `i` its intervals are
intervals of the other.  A subdiagram which contains with a family all its pieces is hereditary.
Such a subdiagram gives a condition on spans in the direction `i`: all pieces inside the span lie
in it.  A cut is regular on a family when at the points over it the members submerse onto the
times from its direction on; in a direction of space this says that the members miss the cut.

## Main definitions

* `TangleGeneral.Excision.CutModel.IsPiece i v w c`, `CutModel.IsHereditary Y i`.
* `TangleGeneral.Excision.CutModel.slabCondition Y i v`: the condition on spans of a family.
* `TangleGeneral.Excision.CutModel.IsRegular v i q`: regular cuts.

## Main results

* `TangleGeneral.Excision.CutModel.isPiece_map`, `isPiece_pull`, `IsPiece.pull`.
* `TangleGeneral.Excision.CutModel.isSpanMonotone_slabCondition`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open CobordismLow

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {K K' K'' : Fin N → ℕ} {L L' L'' : SimplexCategoryᵒᵖ}

/-- A piece from the direction `i` on: the family cut down to a smaller box over a map of
parameters, whose intervals in the directions before `i` are intervals of the family. -/
structure IsPiece (i : ℕ) (v : (M.level K).obj L) (w : (M.level K').obj L')
    (c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)) : Prop where
  eq_regrid : ∀ s, w.1 s = M.regrid (M.base (w.1 s)).lo (M.base (w.1 s)).hi (v.1 (c s))
  pullback : ∀ j : Fin N, (j : ℕ) < i → ∃ θ, Cuts.IsPullback (intervals v j) (intervals w j) c θ
  span : ∀ j s, (intervals v j).lo 0 (c s) ≤ (intervals w j).lo 0 s ∧
    (intervals w j).hi (Fin.last _) s ≤ (intervals v j).hi (Fin.last _) (c s)

namespace IsPiece

variable {i i' : ℕ} {v : (M.level K).obj L} {w : (M.level K').obj L'}
  {x : (M.level K'').obj L''}
  {c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)}
  {c' : C(Canon.TopologicalSimplex L''.unop.len, Canon.TopologicalSimplex L'.unop.len)}

/-- Every family is a piece of itself. -/
protected theorem refl (i : ℕ) (v : (M.level K).obj L) : IsPiece i v v (ContinuousMap.id _) where
  eq_regrid s := (M.regrid_self v.2 s).symm
  pullback _ _ := ⟨OrderHom.id, CobordismLow.Cuts.isPullback_id _⟩
  span _ _ := ⟨le_rfl, le_rfl⟩

/-- A piece of a piece is a piece. -/
theorem trans (h : IsPiece i v w c) (h' : IsPiece i w x c') : IsPiece i v x (c.comp c') where
  eq_regrid s := by
    refine ((h'.eq_regrid s).trans (congrArg _ (h.eq_regrid (c' s)))).trans ?_
    exact M.regrid_regrid _ fun j ↦ h'.span j s
  pullback j hj := by
    obtain ⟨θ, hθ⟩ := h.pullback j hj
    obtain ⟨θ', hθ'⟩ := h'.pullback j hj
    exact ⟨θ.comp θ', hθ.comp hθ'⟩
  span j s := ⟨(h.span j (c' s)).1.trans (h'.span j s).1, (h'.span j s).2.trans (h.span j (c' s)).2⟩

/-- A piece from a direction on is one from each earlier direction on. -/
theorem mono (h : IsPiece i v w c) (hi : i' ≤ i) : IsPiece i' v w c :=
  { h with pullback := fun j hj ↦ h.pullback j (hj.trans_le hi) }

/-- Of two pieces of one family the one inside the other is a piece of it. -/
theorem of_le {K'' : Fin N → ℕ} {w' : (M.level K'').obj L'} (h : IsPiece i v w c)
    (h' : IsPiece i v w' c)
    (hpull : ∀ j : Fin N, (j : ℕ) < i →
      ∃ θ, Cuts.IsPullback (intervals w j) (intervals w' j) id θ)
    (hspan : ∀ j s, (intervals w j).lo 0 s ≤ (intervals w' j).lo 0 s ∧
      (intervals w' j).hi (Fin.last _) s ≤ (intervals w j).hi (Fin.last _) s) :
    IsPiece i w w' (ContinuousMap.id _) where
  eq_regrid s := by
    refine (h'.eq_regrid s).trans ?_
    rw [ContinuousMap.id_apply, h.eq_regrid s]
    exact (M.regrid_regrid _ fun j ↦ hspan j s).symm
  pullback := hpull
  span := hspan

/-- The member of a piece is that of the family inside the smaller box. -/
theorem part_eq (h : IsPiece i v w c) (s : Canon.TopologicalSimplex L'.unop.len) :
    (M.base (w.1 s)).part 0 = (M.base (v.1 (c s))).part 0 ∩
      timesInside (M.base (w.1 s)).lo (M.base (w.1 s)).hi :=
  (congrArg (fun μ ↦ (M.base μ).part 0) (h.eq_regrid s)).trans
    (congrArg (fun μ : FamilyMember N 1 K' ↦ μ.part 0) (M.base_regrid _ _ _))

end IsPiece

/-- Selection of intervals gives a piece from every direction on. -/
theorem isPiece_map (i : ℕ) {d d' : (Fin N → SimplexCategory)ᵒᵖ} (f : d ⟶ d')
    (v : (M.diagram.obj d).obj L) :
    IsPiece i v ((M.diagram.map f).app L v) (ContinuousMap.id _) where
  eq_regrid s := by
    change M.select _ (v.1 s) = M.regrid (M.base (M.select _ (v.1 s))).lo
      (M.base (M.select _ (v.1 s))).hi (v.1 s)
    rw [M.base_regrid]
    rfl
  pullback j _ := ⟨(f.unop j).toOrderHom, fun x s ↦
    ⟨lo_map f v j x s, hi_map f v j x s⟩⟩
  span j s := ⟨((intervals v j).monotone_lo s (Fin.zero_le _)).trans (lo_map f v j 0 s).ge,
    (hi_map f v j _ s).le.trans ((intervals v j).monotone_hi s (Fin.le_last _))⟩

/-- The pullback along a continuous map of parameters is a piece from every direction on. -/
theorem isPiece_pull (i : ℕ) {a b : ℕ} (v : (M.level K) _⦋b⦌)
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b)) :
    IsPiece (L := op ⦋b⦌) (L' := op ⦋a⦌) i v ((M.pullbacks K).pull u v) u where
  eq_regrid s := (M.regrid_self v.2 (u s)).symm
  pullback _ _ := ⟨OrderHom.id, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  span _ _ := ⟨le_rfl, le_rfl⟩

/-- The faces and degeneracies give pieces from every direction on. -/
theorem isPiece_simplicial (i : ℕ) (f : L ⟶ L') (v : (M.level K).obj L) :
    IsPiece i v ((M.level K).map f v) (Canon.TopologicalSimplex.map f.unop) where
  eq_regrid _ := (M.regrid_self v.2 _).symm
  pullback _ _ := ⟨OrderHom.id, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  span _ _ := ⟨le_rfl, le_rfl⟩

/-- Pieces pull back along continuous maps of parameters. -/
theorem IsPiece.pull {i a b e : ℕ} {v : (M.level K) _⦋a⦌} {w : (M.level K') _⦋b⦌}
    {c : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex a)}
    (h : IsPiece (L := op ⦋a⦌) (L' := op ⦋b⦌) i v w c)
    (u : C(Canon.TopologicalSimplex e, Canon.TopologicalSimplex b)) :
    IsPiece (L := op ⦋e⦌) (L' := op ⦋e⦌) i ((M.pullbacks K).pull (c.comp u) v)
      ((M.pullbacks K').pull u w) (ContinuousMap.id _) where
  eq_regrid s := h.eq_regrid (u s)
  pullback j hj := by
    obtain ⟨θ, hθ⟩ := h.pullback j hj
    exact ⟨θ, fun x s ↦ hθ x (u s)⟩
  span j s := h.span j (u s)

/-- At the points over a cut the members submerse onto the times from its direction on. -/
def IsRegular (v : (M.level K).obj L) (i : Fin N) (q : ℚ × ℚ) : Prop :=
  ∀ s, ∀ e ∈ (M.base (v.1 s)).part 0, e.2 i ∈ Icc (q.1 : ℝ) q.2 →
    SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 s)).part 0) e)) i

/-- A cut inside a regular one is regular. -/
theorem IsRegular.mono {v : (M.level K).obj L} {i : Fin N} {q q' : ℚ × ℚ}
    (h : IsRegular v i q) (h₁ : q.1 ≤ q'.1) (h₂ : q'.2 ≤ q.2) : IsRegular v i q' :=
  fun s e he hd ↦ h s e he ⟨(Rat.cast_le.2 h₁).trans hd.1, hd.2.trans (Rat.cast_le.2 h₂)⟩

/-- A regular cut stays regular on a piece. -/
theorem IsPiece.isRegular {j : ℕ} {v : (M.level K).obj L} {w : (M.level K').obj L'}
    {c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)}
    (h : IsPiece j v w c) {i : Fin N} {q : ℚ × ℚ} (hq : IsRegular v i q) : IsRegular w i q := by
  intro s e he hd
  rw [h.part_eq s] at he ⊢
  rw [tangentConeAt_inter_nhds ((isOpen_timesInside _ _).mem_nhds he.2)]
  exact hq (c s) e he.1 hd

variable (Y : Local.Sub M.diagram) (i : ℕ) (i₀ : Fin N)

/-- A subdiagram which contains with a family all its pieces from the direction `i` on. -/
def IsHereditary : Prop :=
  ∀ ⦃d d' : (Fin N → SimplexCategory)ᵒᵖ⦄ ⦃L L' : SimplexCategoryᵒᵖ⦄
    (v : (M.diagram.obj d).obj L) (w : (M.diagram.obj d').obj L')
    (c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)),
    IsPiece i v w c → Y.Mem v → Y.Mem w

/-- The condition on spans in the direction `i`: every piece of the family inside the span is in
the subdiagram. -/
def slabCondition (v : (M.level K).obj L) : CobordismLow.Cuts.SpanCondition L.unop.len :=
  fun lo hi ↦ ∀ {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ}
    (w : (M.diagram.obj d').obj L')
    (c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)),
    IsPiece i₀ v w c →
      (∀ s, lo (c s) ≤ (intervals w i₀).lo 0 s ∧
        (intervals w i₀).hi (Fin.last _) s ≤ hi (c s)) →
        Y.Mem w

variable {Y i} {i₀}

/-- The condition on spans passes to smaller spans. -/
theorem isSpanMonotone_slabCondition (v : (M.level K).obj L) :
    CobordismLow.Cuts.IsSpanMonotone (slabCondition Y i₀ v) :=
  fun _ _ _ _ hlo _ hhi h _ _ w c hw hspan ↦
    h w c hw fun s ↦ ⟨(hlo _).trans (hspan s).1, (hspan s).2.trans (hhi _)⟩

/-- The condition on spans of a piece follows from that of the family. -/
theorem IsPiece.slabCondition {v : (M.level K).obj L} {w : (M.level K').obj L'}
    {c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)}
    (h : IsPiece i₀ v w c) ⦃lo hi : Canon.TopologicalSimplex L.unop.len → ℝ⦄
    (hP : CutModel.slabCondition Y i₀ v lo hi) :
    CutModel.slabCondition Y i₀ w (lo ∘ c) (hi ∘ c) :=
  fun x c' hx hspan ↦ hP x (c.comp c') (h.trans hx) hspan

/-- All spans of a member of a hereditary subdiagram satisfy the condition. -/
theorem IsHereditary.slabCondition (hY : IsHereditary Y i₀)
    {d : (Fin N → SimplexCategory)ᵒᵖ} {v : (M.diagram.obj d).obj L} (h : Y.Mem v)
    (lo hi : Canon.TopologicalSimplex L.unop.len → ℝ) : CutModel.slabCondition Y i₀ v lo hi :=
  fun w c hw _ ↦ hY v w c hw h

/-- A map of indices with a smaller face carries a family to a smaller piece. -/
theorem isPiece_map_map {d d' d'' : (Fin N → SimplexCategory)ᵒᵖ} (v : (M.diagram.obj d).obj L)
    (f : d ⟶ d') (g : d ⟶ d'')
    (hlo : (g.unop i₀).toOrderHom 0 ≤ (f.unop i₀).toOrderHom 0)
    (hhi : (f.unop i₀).toOrderHom (Fin.last _) ≤ (g.unop i₀).toOrderHom (Fin.last _))
    (hface : ∀ j, j ≠ i₀ → range (f.unop j).toOrderHom ⊆ range (g.unop j).toOrderHom) :
    IsPiece i₀ ((M.diagram.map g).app L v) ((M.diagram.map f).app L v) (ContinuousMap.id _) := by
  classical
  have hends : ∀ j, (g.unop j).toOrderHom 0 ≤ (f.unop j).toOrderHom 0 ∧
      (f.unop j).toOrderHom (Fin.last _) ≤ (g.unop j).toOrderHom (Fin.last _) := fun j ↦ by
    rcases eq_or_ne j i₀ with rfl | hj
    · exact ⟨hlo, hhi⟩
    · obtain ⟨y, hy⟩ := hface j hj ⟨0, rfl⟩
      obtain ⟨z, hz⟩ := hface j hj ⟨Fin.last _, rfl⟩
      exact ⟨hy ▸ (g.unop j).toOrderHom.monotone (Fin.zero_le y),
        hz ▸ (g.unop j).toOrderHom.monotone (Fin.le_last z)⟩
  refine (isPiece_map i₀ g v).of_le (isPiece_map i₀ f v) (fun j hj ↦ ?_) fun j s ↦ ?_
  · let S := fun x ↦ Finset.univ.filter fun y ↦ (g.unop j).toOrderHom y = (f.unop j).toOrderHom x
    have hS : ∀ x, (S x).Nonempty := fun x ↦ by
      obtain ⟨y, hy⟩ := hface j (ne_of_lt (Fin.lt_def.2 hj)) ⟨x, rfl⟩
      exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    have hθ : ∀ x, (g.unop j).toOrderHom ((S x).min' (hS x)) = (f.unop j).toOrderHom x := fun x ↦
      (Finset.mem_filter.1 ((S x).min'_mem (hS x))).2
    refine ⟨⟨fun x ↦ (S x).min' (hS x), fun x x' hx ↦ ?_⟩, fun x s ↦ ⟨?_, ?_⟩⟩
    · rcases ((f.unop j).toOrderHom.monotone hx).eq_or_lt with e | e
      · exact le_of_eq (by simp [S, e])
      · by_contra hlt
        exact absurd ((g.unop j).toOrderHom.monotone (le_of_not_ge hlt)) (by
          rw [hθ, hθ]
          exact not_le.2 e)
    · exact (lo_map f v j x s).trans ((congrArg (fun y ↦ (intervals v j).lo y s) (hθ x).symm).trans
        (lo_map g v j _ s).symm)
    · exact (hi_map f v j x s).trans ((congrArg (fun y ↦ (intervals v j).hi y s) (hθ x).symm).trans
        (hi_map g v j _ s).symm)
  · rw [lo_map, lo_map, hi_map, hi_map]
    exact ⟨(intervals v j).monotone_lo s (hends j).1, (intervals v j).monotone_hi s (hends j).2⟩

end TangleGeneral.Excision.CutModel
