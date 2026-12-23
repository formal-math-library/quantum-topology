import Canon.Lemmas.FurtherTheory.OpenParts
import Canon.Published3.FactorizationHomology.FramedDiscs
import Canon.Published3.InfinityCat.LittleDiscs

/-!
# Rectilinear embeddings of discs as framed embeddings

A rectilinear embedding `v ↦ a v + b`, `a > 0`, of the open unit disc in itself is a framed
embedding: the scalars `aᵗ`, for `0 ≤ t ≤ 1`, join the standard framing to the one pulled back. This
compares the little discs operad with the framed embeddings of discs.

## Main definitions

* `Published3.rectilinearToFramed n`: the functor from the category of operators of the little
  `n`-discs operad to the category of families of framed `n`-manifolds. It is continuous on the
  spaces of morphisms (`Published3.continuous_rectilinearToFramed`).
-/

universe w

noncomputable section

namespace Published3

open CategoryTheory FactorizationHomology InfinityCat
open scoped ContDiff unitInterval

variable {n : ℕ}

/-- The scalar matrix `aᵗ`, for a positive number `a` and a real exponent `t`. -/
def scalarPower (n : ℕ) {a : ℝ} (ha : 0 < a) (t : ℝ) : GLn n :=
  Units.map (algebraMap ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).toMonoidHom
    (Units.mk0 (a ^ t) (Real.rpow_pos_of_pos ha t).ne')

theorem scalarPower_apply {a : ℝ} (ha : 0 < a) (t : ℝ) (v : Fin n → ℝ) :
    (scalarPower n ha t : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = a ^ t • v :=
  rfl

theorem continuous_scalarPower {X : Type*} [TopologicalSpace X] {a t : X → ℝ} (ha : Continuous a)
    (ht : Continuous t) (h : ∀ x, 0 < a x) : Continuous fun x => scalarPower n (h x) (t x) := by
  have hc : Continuous fun x => a x ^ t x := ha.rpow ht fun x => Or.inl (h x).ne'
  exact (Continuous.units_map _ (continuous_algebraMap ℝ _)).comp
    (Units.continuous_iff.2 ⟨hc, hc.inv₀ fun x => (Real.rpow_pos_of_pos (h x) _).ne'⟩)

/-- The map `v ↦ a v + b` of `ℝⁿ`, with `a > 0`, as a framed embedding of the framed manifold `ℝⁿ`
in itself: the homotopy from the standard framing to the one pulled back is the path `t ↦ aᵗ`. -/
def framedAffine {a : ℝ} (ha : 0 < a) (b : Fin n → ℝ) :
    Emb1 (Sum.inr (FramedManifold.lin (1 : GLn n)) : Piece n) (Sum.inr (FramedManifold.lin 1)) :=
  ⟨(⟨fun p => FrGraph.linHomeomorph _ (a • p.1.2 + b), by fun_prop⟩,
    ⟨fun q => scalarPower n ha q.2, continuous_scalarPower continuous_const
      (continuous_subtype_val.comp continuous_snd) fun _ => ha⟩), by
    refine ⟨?_, fun p => ?_, fun r U f g hU hf hg => ?_⟩
    · exact ((FrGraph.linHomeomorph ((1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).symm.trans
        (((Homeomorph.smulOfNeZero a ha.ne').trans (Homeomorph.addRight b)).trans
          (FrGraph.linHomeomorph _))).isOpenEmbedding
    · exact Units.ext (ContinuousLinearMap.ext fun v => show a ^ ((0 : I) : ℝ) • v = v by simp)
    · have hd : ∀ y ∈ U, HasFDerivAt (fun y => ((0 : Fin 0 → ℝ), a • (f y).2 + b))
          ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod
            (a • (ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y))) y := fun y hy =>
        (hasFDerivAt_const _ y).prodMk ((((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt
          (by simp)).hasFDerivAt.snd.const_smul a).add_const b)
      refine ⟨0, fun y => (0, a • (f y).2 + b),
        contDiffOn_const.prodMk ((hf.snd.const_smul a).add contDiffOn_const),
        fun y => ⟨?_, fun v w hw => ?_⟩⟩
      · refine Prod.ext (toInf_zero ((0 : Fin 0 → ℝ), a • (f y).2 + b) ▸ rfl) ?_
        exact congrArg (a • · + b) (congrArg Prod.snd (hg y) :)
      · rw [(hd y y.2).fderiv]
        obtain rfl : w = (fderiv ℝ f y v).2 := hw.2.2
        exact ⟨rfl, toInf_zero _ ▸ rfl, show a ^ ((1 : I) : ℝ) • (fderiv ℝ f y v).2 =
          a • (fderiv ℝ f y v).2 by simp⟩⟩

/-- A rectilinear embedding `v ↦ a v + b` of the open unit disc in itself as a framed embedding. -/
def framedRectilinear {X Y : UnitDisc n} (d : X ⟶ Y) :
    Emb1 (Sum.inr (openDisc n) : Piece n) (Sum.inr (openDisc n)) :=
  FurtherTheory.OpenParts.cut (framedAffine d.radius_pos d.centre.ofLp) _ _ fun p hp =>
    mem_ball_zero_iff.1 ((UnitDisc.points n).map d ⟨WithLp.toLp 2 p.1.2, mem_ball_zero_iff.2 hp⟩).2

theorem framedRectilinear_id (X : UnitDisc n) : framedRectilinear (𝟙 X) = Emb1.id _ := by
  refine Emb1.ext (ContinuousMap.ext fun p => Subtype.ext (Prod.ext ?_ ?_))
    (ContinuousMap.ext fun q => Units.ext (ContinuousLinearMap.ext fun v => ?_))
  · obtain ⟨_, _, h⟩ := p.2
    exact h.1.1.symm
  · exact (congrArg (· + 0) (one_smul ℝ p.1.2)).trans (add_zero _)
  · exact (congrArg (· • v) (Real.one_rpow _)).trans (one_smul ℝ v)

theorem framedRectilinear_comp {X Y Z : UnitDisc n} (d : X ⟶ Y) (e : Y ⟶ Z) :
    framedRectilinear (d ≫ e) = (framedRectilinear e).comp (framedRectilinear d) := by
  refine Emb1.ext (ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl ?_))
    (ContinuousMap.ext fun q => Units.ext (ContinuousLinearMap.ext fun v => ?_))
  · change (e.radius * d.radius) • p.1.2 + (e.radius • d.centre.ofLp + e.centre.ofLp) =
      e.radius • (d.radius • p.1.2 + d.centre.ofLp) + e.centre.ofLp
    rw [smul_add, mul_smul, add_assoc]
  · exact (congrArg (· • v) (Real.mul_rpow e.radius_pos.le d.radius_pos.le)).trans (mul_smul _ _ v)

theorem continuous_framedRectilinear (X Y : UnitDisc n) :
    Continuous (framedRectilinear : (X ⟶ Y) → _) := by
  have h : Continuous fun d : X ⟶ Y => (d.radius, d.centre) := continuous_induced_dom
  refine Emb1.continuous_iff.2 ⟨Continuous.subtype_mk (continuous_const.prodMk ?_) _, ?_⟩
  · have h' := h.comp (continuous_fst (Y := (openDisc n).support))
    exact (h'.fst.smul (continuous_subtype_val.comp continuous_snd).snd).add
      ((PiLp.continuous_ofLp 2 _).comp h'.snd)
  · exact continuous_scalarPower (h.fst.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd.snd) fun q => q.1.radius_pos

/-- What a morphism of families of discs does with one of the discs, as part of a morphism of
families of framed manifolds. -/
def framedSlot {X Y : LittleDiscs n} {i : Fin X.1} (c : OperadicNerve.Fam.Component X Y i) :
    FrFam.Slot (Sum.inr (openDisc n)) (discFamily.{w} n Y.1) :=
  Sum.map id (Sigma.map id fun _ => framedRectilinear) c

theorem framedSlot_comp {X Y Z : LittleDiscs n} {i : Fin X.1}
    (c : OperadicNerve.Fam.Component X Y i) (g : ∀ j : Fin Y.1, OperadicNerve.Fam.Component Y Z j) :
    framedSlot.{w} (OperadicNerve.Fam.compComponent c g) =
      FrFam.Slot.comp (Y := discFamily.{w} n Y.1) (fun j => framedSlot (g j)) (framedSlot c) := by
  rcases c with c | ⟨j, d⟩
  · rfl
  · change framedSlot (Sum.map id (Sigma.map id fun _ e => d ≫ e) (g j)) =
      Sum.map _ _ (framedSlot.{w} (g j))
    rcases g j with c | ⟨l, e⟩
    · rfl
    · exact congrArg (fun e => (Sum.inr ⟨l, e⟩ :
        FrFam.Slot (Sum.inr (openDisc n)) (discFamily.{w} n Z.1))) (framedRectilinear_comp d e)

theorem exists_eq_of_framedSlot_eq {X Y : LittleDiscs n} {i : Fin X.1} {j : Fin Y.1}
    {c : OperadicNerve.Fam.Component X Y i}
    {e : Emb1 (Sum.inr (openDisc n) : Piece n) (Sum.inr (openDisc n))}
    (h : framedSlot.{w} c = Sum.inr ⟨j, e⟩) :
    ∃ d : X.2 i ⟶ Y.2 j, c = Sum.inr ⟨j, d⟩ ∧ framedRectilinear d = e := by
  rcases c with c | ⟨l, d⟩
  · exact (Sum.inl_ne_inr h).elim
  · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl : l = j := h₁
    exact ⟨d, rfl, eq_of_heq h₂⟩

theorem isDisjoint_framedSlot {X Y : LittleDiscs n} (f : X ⟶ Y) :
    FrFam.Slot.IsDisjoint (X := discFamily.{w} n X.1) (Y := discFamily.{w} n Y.1)
      fun i => framedSlot (f.1 i) := by
  have hp (p : (openDisc n).support) :
      WithLp.toLp 2 p.1.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_ball_zero_iff.2 ((FramedManifold.mem_support_restrict_iff _ _ _).1 p.2).2
  intro i i' j e e' hi h h'
  obtain ⟨d, hd, rfl⟩ := exists_eq_of_framedSlot_eq h
  obtain ⟨d', hd', rfl⟩ := exists_eq_of_framedSlot_eq h'
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.1 (f.2.2 i i' j d d' hi hd hd') ⟨⟨_, hp p⟩, rfl⟩ ⟨⟨_, hp q⟩,
    Subtype.ext (congrArg (fun x : (openDisc n).support => WithLp.toLp 2 x.1.2) hq)⟩

/-- **Rectilinear embeddings as framed embeddings**: the functor from the category of operators of
the little `n`-discs operad to the category of families of framed `n`-manifolds and framed
embeddings. It sends `⟨k⟩` to the family of `k` open unit discs, and a rectilinear embedding
`v ↦ a v + b` to itself, with the homotopy of framings that is `aᵗ` at the time `t`.

See more: standard textbooks
Convention: the discs are open unit discs; a framed embedding carries a homotopy from the standard framing to the one pulled back, and for `v ↦ a v + b` it is the path `t ↦ aᵗ` of scalars. -/
def rectilinearToFramed (n : ℕ) : LittleDiscs n ⥤ FrFam.{w} n where
  obj X := discFamily n X.1
  map f := ⟨fun i => framedSlot (f.1 i), isDisjoint_framedSlot f⟩
  map_id X := Subtype.ext <| funext fun i => congrArg (fun e => (Sum.inr ⟨i, e⟩ :
    FrFam.Slot (Sum.inr (openDisc n)) (discFamily.{w} n X.1))) (framedRectilinear_id _)
  map_comp f g := Subtype.ext <| funext fun i => framedSlot_comp.{w} (f.1 i) g.1

/-- Rectilinear embeddings as framed embeddings, on spaces of morphisms. -/
theorem continuous_rectilinearToFramed (X Y : LittleDiscs n) :
    Continuous fun f : X ⟶ Y => (rectilinearToFramed.{w} n).map f := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h : Continuous (framedSlot.{w} : OperadicNerve.Fam.Component X Y i → _) :=
    continuous_id.sumMap (Continuous.sigma_map fun j => continuous_framedRectilinear _ _)
  exact h.comp ((continuous_apply i).comp continuous_subtype_val)

end Published3
