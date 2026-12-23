import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SphereWedgeTopology
import Canon.Other.Proofs.Lemmas.StableHomotopy.CompactifiedVectors
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageThomCylinder
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionShift

/-!
# The bottom of the next stage

The part of the Thom space of the stage `L + 1` with last height zero is the suspension of the Thom
space of the stage `L` by the new block of coordinates, and for a datum whose subgroup is the whole
group the Thom space of the stage `0` is the sphere of dimension zero.

## Main results

* `Canon.StableHomotopy.ThomDatum.bijective_bottomMap`
* `Canon.StableHomotopy.ThomDatum.bijective_zeroStageMap`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix OnePoint Topology Topology.Homotopy LinkHomology
open scoped unitInterval

namespace ThomDatum

variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : ℕ)

/-- A vector of the next stage as its old blocks and its new one. -/
def splitBlock : StageVector ι (L + 1) ≃ₜ StageVector ι L × (ι → ℝ) where
  toFun v := (fun c => v (c.1.castSucc, c.2), fun k => v (Fin.last (L + 1), k))
  invFun p c := Fin.lastCases (p.2 c.2) (fun i => p.1 (i, c.2)) c.1
  left_inv v := funext fun ⟨i, k⟩ => by induction i using Fin.lastCases <;> simp
  right_inv p := by simp
  continuous_toFun :=
    (continuous_pi fun c => continuous_apply (c.1.castSucc, c.2)).prodMk
      (continuous_pi fun k => continuous_apply (Fin.last (L + 1), k))
  continuous_invFun := continuous_pi fun ⟨i, k⟩ => by
    induction i using Fin.lastCases with
    | last => simpa [Function.comp_def] using (continuous_apply k).comp continuous_snd
    | cast i => simpa [Function.comp_def] using (continuous_apply (i, k)).comp continuous_fst

/-- Old blocks and a new one as vectors of the next stage, infinity when one of them is. -/
def joinBlock : OnePoint (StageVector ι L) × OnePoint (ι → ℝ) → OnePoint (StageVector ι (L + 1)) :=
  collapseMap fun v => (((splitBlock L v).1 : OnePoint _), ((splitBlock L v).2 : OnePoint _))

omit [Fintype ι] [DecidableEq ι] in
theorem isOpenEmbedding_splitBlock : IsOpenEmbedding fun v : StageVector ι (L + 1) =>
    (((splitBlock L v).1 : OnePoint (StageVector ι L)), ((splitBlock L v).2 : OnePoint (ι → ℝ))) :=
  (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe).comp
    (splitBlock L).isOpenEmbedding

omit [DecidableEq ι] in
theorem continuous_joinBlock : Continuous (joinBlock (ι := ι) L) :=
  continuous_collapseMap (isOpenEmbedding_splitBlock L)

omit [Fintype ι] [DecidableEq ι] in
theorem joinBlock_split (v : StageVector ι (L + 1)) :
    joinBlock L (((splitBlock L v).1 : OnePoint (StageVector ι L)),
      ((splitBlock L v).2 : OnePoint (ι → ℝ))) = (v : OnePoint (StageVector ι (L + 1))) :=
  (isOpenEmbedding_splitBlock L).injective.extend_apply
    (OnePoint.some : StageVector ι (L + 1) → OnePoint (StageVector ι (L + 1))) (fun _ => ∞) v

omit [Fintype ι] [DecidableEq ι] in
theorem joinBlock_infty {p : OnePoint (StageVector ι L) × OnePoint (ι → ℝ)}
    (h : p.1 = ∞ ∨ p.2 = ∞) : joinBlock L p = ∞ := by
  unfold joinBlock collapseMap
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨v, rfl⟩
  exact h.elim (coe_ne_infty _) (coe_ne_infty _)

omit [DecidableEq ι] in
theorem eq_of_joinBlock_eq_coe {p : OnePoint (StageVector ι L) × OnePoint (ι → ℝ)}
    {v : StageVector ι (L + 1)} (h : joinBlock L p = (v : OnePoint _)) :
    p = (((splitBlock L v).1 : OnePoint (StageVector ι L)),
      ((splitBlock L v).2 : OnePoint (ι → ℝ))) := by
  by_cases hp : ∃ u : StageVector ι (L + 1), (((splitBlock L u).1 : OnePoint (StageVector ι L)),
      ((splitBlock L u).2 : OnePoint (ι → ℝ))) = p
  · obtain ⟨u, rfl⟩ := hp
    rw [joinBlock_split] at h
    rw [OnePoint.coe_injective h]
  · unfold joinBlock collapseMap at h
    rw [Function.extend_apply' _ _ _ hp] at h
    exact absurd h.symm (coe_ne_infty v)

variable (D : ThomDatum ι)

theorem stageFrame_joinLast_zero (x : JoinStage D.K L) (j : ι) (v : StageVector ι (L + 1)) :
    ∑ c, D.stageFrame (L + 1) (x.joinLast 1 0) j c * v c =
      ∑ c, D.stageFrame L x j c * (splitBlock L v).1 c := by
  have e : ∀ c, D.stageFrame (L + 1) (x.joinLast 1 0) j c =
      extendVector L (D.stageFrame L x j) c := fun c => by
    have := congrFun (congrFun (D.stageFrame_joinLast L x 0) j) c
    simpa [oldBlocks] using this
  simp [e, Fintype.sum_prod_type, Fin.sum_univ_castSucc, splitBlock]

/-- A cube and a point of a stage as a point of the next with last height zero. -/
def bottomPoint (p : (Fin (Fintype.card ι) → I) × D.StagePoint L) : D.StagePoint (L + 1) :=
  ⟨(p.2.1.1.joinLast 1 0,
      joinBlock L (p.2.1.2, compactifiedVectors ι (SphereWedge.mk () p.1))), fun v hv j => by
    rw [D.stageFrame_joinLast_zero]
    exact p.2.2 _ (congrArg Prod.fst (eq_of_joinBlock_eq_coe L hv)) j⟩

theorem bottomPoint_smul (u : Fin (Fintype.card ι) → I) (g : D.K) (a : D.StagePoint L) :
    D.bottomPoint L (u, g • a) = g • D.bottomPoint L (u, a) := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  show (g • a.1.1).joinLast 1 0 = g • a.1.1.joinLast 1 0
  rw [JoinStage.smul_joinLast]
  exact JoinStage.joinLast_zero_eq _ _ _

/-- The class of a cube and a class of the stage. -/
def bottomClass (p : (Fin (Fintype.card ι) → I) × D.StageThom L) : D.StageThom (L + 1) :=
  Quotient.lift (fun a => Quotient.mk _ (D.bottomPoint L (p.1, a))) (fun a b h => by
    refine Quotient.sound ?_
    rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
    · exact Or.inl ⟨joinBlock_infty L (Or.inl ha), joinBlock_infty L (Or.inl hb)⟩
    · exact Or.inr ⟨g, hg, (D.bottomPoint_smul L p.1 g a).symm⟩) p.2

theorem continuous_bottomClass : Continuous (D.bottomClass L) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := D.bottomClass L) ?_
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  exact (JoinStage.continuous_joinLast.comp
    (((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_const).prodMk continuous_const)).prodMk
    ((continuous_joinBlock L).comp ((continuous_snd.comp (continuous_subtype_val.comp
      continuous_snd)).prodMk ((compactifiedVectors ι).continuous.comp
        ((SphereWedge.continuous_mk ()).comp continuous_fst))))

theorem bottomClass_mem (p : (Fin (Fintype.card ι) → I) × D.StageThom L) :
    D.bottomClass L p ∈ D.stageBottom L := by
  obtain ⟨u, z⟩ := p
  induction z using Quotient.inductionOn with
  | _ a => exact ⟨_, Or.inr (JoinStage.height_joinLast_last a.1.1 1 0), rfl⟩

theorem bottomClass_eq_base {p : (Fin (Fintype.card ι) → I) × D.StageThom L}
    (h : IsCollapsed (D.StageThom L) (D.stageBase L) (Fintype.card ι) p) :
    D.bottomClass L p = D.stageBase (L + 1) := by
  obtain ⟨u, z⟩ := p
  induction z using Quotient.inductionOn with
  | _ a =>
    refine Quotient.sound (Or.inl ⟨joinBlock_infty L ?_, rfl⟩)
    rcases h with hu | hz
    · exact Or.inr (by rw [SphereWedge.mk_eq_base hu, compactifiedVectors_base])
    · rcases Quotient.exact (s := D.stageSetoid L) hz with ⟨ha, -⟩ | ⟨g, -, hg⟩
      · exact Or.inl ha
      · exact Or.inl (congrArg (fun q : D.StagePoint L => q.1.2) hg)

/-- The suspension of the Thom space of a stage mapped to the bottom of the next. -/
def bottomMap : C(sphereSmash (D.StageThom L) (D.stageBase L) (Fintype.card ι), D.bottomSpace L) where
  toFun := Quot.lift (fun p => ⟨D.bottomClass L p, D.bottomClass_mem L p⟩)
    fun _ _ h => Subtype.ext ((D.bottomClass_eq_base L h.1).trans (D.bottomClass_eq_base L h.2).symm)
  continuous_toFun := continuous_quot_lift _ ((D.continuous_bottomClass L).subtype_mk _)

theorem bottomMap_base :
    D.bottomMap L (sphereSmashBase (D.StageThom L) (D.stageBase L) (Fintype.card ι)) =
      D.bottomBase L :=
  Subtype.ext (D.bottomClass_eq_base L
    (p := ((fun _ => 0 : Fin (Fintype.card ι) → I), D.stageBase L)) (Or.inr rfl))

theorem bijective_bottomMap : Function.Bijective (D.bottomMap L) := by
  refine ⟨fun p q h => ?_, fun b => ?_⟩
  · induction p using Quot.ind with
    | mk p =>
      obtain ⟨u, z⟩ := p
      induction z using Quotient.inductionOn with
      | _ a =>
        induction q using Quot.ind with
        | mk q =>
          obtain ⟨u', z'⟩ := q
          induction z' using Quotient.inductionOn with
          | _ a' =>
            have collapsed : ∀ (u : Fin (Fintype.card ι) → I) (a : D.StagePoint L),
                (D.bottomPoint L (u, a)).1.2 = ∞ →
                IsCollapsed (D.StageThom L) (D.stageBase L) _ (u, Quotient.mk _ a) := by
              intro u a ha
              by_cases hu : u ∈ Cube.boundary (Fin (Fintype.card ι))
              · exact Or.inl hu
              · by_cases hv : a.1.2 = ∞
                · exact Or.inr (Quotient.sound (Or.inl ⟨hv, rfl⟩))
                · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hv
                  obtain ⟨w, hw⟩ := (OnePoint.ne_infty_iff_exists
                    (x := compactifiedVectors ι (SphereWedge.mk () u))).1 fun e =>
                      hu (SphereWedge.mk_eq_base_iff.1 ((compactifiedVectors ι).injective
                        (e.trans (compactifiedVectors_base ι).symm)))
                  have e := joinBlock_split L ((splitBlock L).symm (v, w))
                  rw [(splitBlock L).apply_symm_apply] at e
                  rw [show (D.bottomPoint L (u, a)).1.2 = joinBlock L (a.1.2,
                    compactifiedVectors ι (SphereWedge.mk () u)) from rfl, ← hv, ← hw, e] at ha
                  exact absurd ha (coe_ne_infty _)
            rcases Quotient.exact (congrArg Subtype.val h) with ⟨ha, ha'⟩ | ⟨g, hg, e⟩
            · exact Quot.sound ⟨collapsed u a ha, collapsed u' a' ha'⟩
            · have e' : (g • D.bottomPoint L (u, a)).1.2 = (D.bottomPoint L (u', a')).1.2 :=
                congrArg (fun q : D.StagePoint (L + 1) => q.1.2) e
              have ev : (D.bottomPoint L (u, a)).1.2 = (D.bottomPoint L (u', a')).1.2 := e'
              by_cases hinf : (D.bottomPoint L (u, a)).1.2 = ∞
              · exact Quot.sound ⟨collapsed u a hinf, collapsed u' a' (ev ▸ hinf)⟩
              · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hinf
                have h₁ := eq_of_joinBlock_eq_coe L hv.symm
                have h₂ := eq_of_joinBlock_eq_coe L (ev.symm.trans hv.symm)
                obtain ⟨hav, haw⟩ := Prod.ext_iff.1 h₁
                obtain ⟨hav', haw'⟩ := Prod.ext_iff.1 h₂
                have ne : (SphereWedge.mk () u : SphereWedge (Fintype.card ι) Unit) ≠
                    SphereWedge.base := fun hb => by
                  simp only [hb, compactifiedVectors_base] at haw
                  exact coe_ne_infty _ haw.symm
                obtain ⟨-, rfl⟩ := SphereWedge.eq_of_mk_eq
                  ((compactifiedVectors ι).injective (haw.trans haw'.symm)) ne
                have ex : g • a.1.1 = a'.1.1 := by
                  have e₁ := congrArg (fun q : D.StagePoint (L + 1) => q.1.1) e
                  exact (JoinStage.eq_of_joinLast_eq
                    ((JoinStage.smul_joinLast g a.1.1 1 0).symm.trans e₁)).2.2 zero_ne_one
                exact congrArg (fun z => Quot.mk _ (u, z))
                  (Quotient.sound (Or.inr ⟨g, hg, Subtype.ext (Prod.ext ex (hav.trans hav'.symm))⟩))
  · obtain ⟨_, ⟨⟨y, v⟩, ha⟩, hy, rfl⟩ := b
    induction v using OnePoint.rec with
    | infty =>
      exact ⟨sphereSmashBase (D.StageThom L) (D.stageBase L) (Fintype.card ι),
        (D.bottomMap_base L).trans (Subtype.ext (Quotient.sound (Or.inl ⟨rfl, rfl⟩)))⟩
    | coe v =>
      obtain ⟨x, k, τ, rfl⟩ := JoinStage.exists_joinLast_eq y
      obtain rfl : τ = 0 := (JoinStage.height_joinLast_last x k τ).symm.trans
        (hy.resolve_left (coe_ne_infty v))
      have hk : x.joinLast k 0 = x.joinLast 1 0 := JoinStage.joinLast_zero_eq x k 1
      obtain ⟨w, hw⟩ := (compactifiedVectors ι).surjective
        ((splitBlock L v).2 : OnePoint (ι → ℝ))
      rcases SphereWedge.exists_mk_or_eq_base w with rfl | ⟨⟨⟩, u, rfl⟩
      · exact absurd hw.symm (coe_ne_infty _)
      · refine ⟨Quot.mk _ (u, Quotient.mk _ ⟨(x, ((splitBlock L v).1 : OnePoint _)),
          fun w' hw' j => ?_⟩), Subtype.ext (congrArg (Quotient.mk _) (Subtype.ext
            (Prod.ext hk.symm ?_)))⟩
        · obtain rfl := OnePoint.coe_injective hw'
          rw [← D.stageFrame_joinLast_zero, ← hk]
          exact ha v rfl j
        · show joinBlock L (_, compactifiedVectors ι (SphereWedge.mk () u)) = _
          rw [hw, joinBlock_split]

/-- The sphere of dimension zero in the Thom space of the stage zero. -/
def zeroStageMap : C(sphereWedge 0 Unit, D.StageThom 0) where
  toFun := Quot.lift (Sum.elim
    (fun _ => Quotient.mk _ ⟨(JoinStage.point, ((0 : StageVector ι 0) : OnePoint _)),
      fun w hw j => by simp [← OnePoint.coe_injective hw]⟩)
    fun _ => D.stageBase 0) (by
      rintro _ _ ⟨z, -, -, i, -⟩
      exact i.elim0)
  continuous_toFun :=
    continuous_quot_lift _ (continuous_sumElim.2 ⟨continuous_const, continuous_const⟩)

/-- When the subgroup is the whole group, the Thom space of the stage zero has two points. -/
theorem bijective_zeroStageMap (hN : D.N = ⊤) : Function.Bijective (D.zeroStageMap) := by
  refine ⟨fun p q h => ?_, fun z => ?_⟩
  · induction p using Quot.ind with
    | mk p => induction q using Quot.ind with
      | mk q =>
        rcases p with ⟨⟨⟩, u⟩ | ⟨⟨⟩⟩ <;> rcases q with ⟨⟨⟩, u'⟩ | ⟨⟨⟩⟩
        · rw [Subsingleton.elim u u']
        · rcases Quotient.exact (s := D.stageSetoid 0) h with ⟨e, -⟩ | ⟨g, -, e⟩
          · exact absurd e (coe_ne_infty _)
          · exact absurd (congrArg (fun q : D.StagePoint 0 => q.1.2) e) (coe_ne_infty _)
        · rcases Quotient.exact (s := D.stageSetoid 0) h with ⟨-, e⟩ | ⟨g, -, e⟩
          · exact absurd e (coe_ne_infty _)
          · exact absurd (congrArg (fun q : D.StagePoint 0 => q.1.2) e).symm (coe_ne_infty _)
        · rfl
  · induction z using Quotient.inductionOn with
    | _ a =>
      obtain ⟨⟨x, v⟩, ha⟩ := a
      induction v using OnePoint.rec with
      | infty => exact ⟨SphereWedge.base, Quotient.sound (Or.inl ⟨rfl, rfl⟩)⟩
      | coe v =>
        refine ⟨SphereWedge.mk () Fin.elim0, Quotient.sound (Or.inr ?_)⟩
        obtain ⟨⟨t, g⟩, ht⟩ := Quotient.exists_rep (x.1 0)
        have ht1 : t = 1 := by
          have := x.2
          rw [Fin.sum_univ_one, ← ht] at this
          exact Subtype.ext this
        subst ht1
        have hv : v = 0 := by
          have h : (D.ρ g : Matrix ι ι ℝ) *ᵥ (fun k => v (0, k)) = 0 := funext fun j => by
            have h0 := ha v rfl j
            simpa [Fintype.sum_prod_type, Fin.sum_univ_one, stageFrame, ← ht, coneMatrix,
              Matrix.mulVec, dotProduct] using h0
          have := congrArg ((D.ρ g : Matrix ι ι ℝ)ᵀ *ᵥ ·) h
          simp only [mulVec_mulVec, mulVec_zero] at this
          rw [(Matrix.mem_orthogonalGroup_iff' ι ℝ).1 (D.ρ g).2, one_mulVec] at this
          funext ⟨i, k⟩
          obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          exact congrFun this k
        subst hv
        refine ⟨g, hN ▸ Subgroup.mem_top g, Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_))
          rfl)⟩
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        show Cone.map (g * ·) ((JoinStage.point : JoinStage D.K 0).1 0) = x.1 0
        rw [← ht]
        simp [JoinStage.point, Cone.mk, Cone.map, Quotient.map_mk]

end ThomDatum

end StableHomotopy

end Canon

end
