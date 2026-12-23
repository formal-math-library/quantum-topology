import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreCofibre

/-!
# The cone of the projection of the homotopy fibre

The paths of the fibre, reversed, extend a map over the cone of the projection of its homotopy
fibre, and the map from this cone to the target is a stable equivalence.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy
open SquareSweep

variable {E F : Spectrum} (φ : E ⟶ F) {n m : ℕ}

/-- The reversed paths of the fibre: a homotopy from the composite of the projection and the map
to the constant map. -/
def fibreNullPath : homotopyFibre φ ⟶ F.paths where
  app n := ⟨fun p : FibreSpace φ n =>
      (p.1.2.comp ⟨σ, unitInterval.continuous_symm⟩ : C(I, F.space n)),
    (ContinuousMap.continuous_precomp _).comp (continuous_snd.comp continuous_subtype_val)⟩
  map_base _ := rfl
  comm _ _ _ := rfl

theorem fibreNullPath_zero :
    fibreNullPath φ ≫ F.pathsEval 0 = fibreProjection φ ≫ φ :=
  Hom.ext (funext fun n => ContinuousMap.ext fun p : FibreSpace φ n =>
    (congrArg p.1.2 unitInterval.symm_zero).trans p.2.2)

theorem fibreNullPath_one :
    fibreNullPath φ ≫ F.pathsEval 1 = trivialMap (homotopyFibre φ) F :=
  Hom.ext (funext fun n => ContinuousMap.ext fun p : FibreSpace φ n =>
    (congrArg p.1.2 unitInterval.symm_one).trans p.2.1)

/-- The map from the cone of the projection of the fibre to the target. -/
def cofibreFibreDesc : cofibre (fibreProjection φ) ⟶ F :=
  cofibreDesc (fibreProjection φ) φ (fibreNullPath φ) (fibreNullPath_zero φ) (fibreNullPath_one φ)

theorem cofibreInclusion_cofibreFibreDesc :
    cofibreInclusion (fibreProjection φ) ≫ cofibreFibreDesc φ = φ :=
  rfl

/-- A loop of the target, suspended, as a loop in the cone of the projection of the fibre. -/
def targetConeLoop (f : Ω^ (Fin m) (F.space n) (F.base n)) :
    Ω^ (Fin (m + 1)) ((cofibre (fibreProjection φ)).space (n + 1))
      ((cofibre (fibreProjection φ)).base (n + 1)) :=
  ⟨⟨fun y => coneMap (fibreProjection φ) (n + 1) (σ (y 0),
      (boundaryPoint φ ⟨⟨fun r => F.structureMap n (r, f (Fin.tail y)),
        (map_continuous _).comp (continuous_id.prodMk continuous_const)⟩,
        F.structureMap_collapse n _ _ (Or.inl rfl),
        F.structureMap_collapse n _ _ (Or.inr (Or.inl rfl))⟩ : FibreSpace φ (n + 1))), by
      refine (coneMap (fibreProjection φ) (n + 1)).continuous.comp
        ((unitInterval.continuous_symm.comp (continuous_apply 0)).prodMk
          ((continuous_boundaryPoint φ (n + 1)).comp (Path.continuous_uncurry_iff.1 ?_)))
      exact (map_continuous (F.structureMap n)).comp (continuous_snd.prodMk (f.1.continuous.comp
        ((continuous_pi fun i : Fin m => continuous_apply i.succ).comp continuous_fst)))⟩,
    fun y ⟨i, hi⟩ => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · show coneMap (fibreProjection φ) (n + 1) (σ (y 0), _) = _
        rcases hi with hi | hi <;> rw [hi]
        · rw [unitInterval.symm_zero]
          exact coneMap_one (fibreProjection φ) _
        · rw [unitInterval.symm_one]
          exact coneMap_zero (fibreProjection φ) _
      · refine Eq.trans (congrArg (fun p => coneMap (fibreProjection φ) (n + 1) (σ (y 0), p)) ?_)
          (coneMap_base _ _)
        exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun r =>
          F.structureMap_collapse n _ _ (Or.inr (Or.inr (f.2 (Fin.tail y) ⟨i, hi⟩)))))⟩

/-- Its image in the target is the suspension. -/
theorem mapLoop_targetConeLoop (f : Ω^ (Fin m) (F.space n) (F.base n)) :
    mapLoop (cofibreFibreDesc φ) (targetConeLoop φ f) = F.suspendLoop f :=
  GenLoop.ext _ _ fun y => by
    show F.structureMap n (σ (σ (y 0)), f (Fin.tail y)) = F.structureMap n (y 0, f (Fin.tail y))
    rw [unitInterval.symm_symm]

/-- The point of the next fibre given by a point of the target, along the adjoint structure
map. -/
def adjointBoundary (n : ℕ) : C(F.space n, FibreSpace φ (1 + n)) :=
  ⟨fun y => ⟨(E.base (1 + n), ⟨fun r => F.adjointApp n y r,
      (F.continuous_adjointApp n).comp (continuous_const.prodMk continuous_id)⟩),
      adjointApp_ends n y (.inl rfl),
      (adjointApp_ends n y (.inr rfl)).trans (φ.map_base (1 + n)).symm⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
    exact ContinuousMap.continuous_of_continuous_uncurry _ (F.continuous_adjointApp n)⟩

theorem adjointBoundary_base :
    adjointBoundary φ n (F.base n) = (homotopyFibre φ).base (1 + n) :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun r => adjointApp_base n r))

theorem adjointApp_homotopyFibre (p : FibreSpace φ n) (t : I) :
    (show FibreSpace φ (1 + n) from (homotopyFibre φ).adjointApp n p t).1.1 =
        E.adjointApp n p.1.1 t ∧
      ∀ r, (show FibreSpace φ (1 + n) from (homotopyFibre φ).adjointApp n p t).1.2 r =
        F.adjointApp n (p.1.2 r) t :=
  ⟨app_adjointApp (fibreProjection φ) n p t, fun r => by
    let ev : homotopyFibre φ ⟶ F :=
      { app := fun n => ⟨fun q : FibreSpace φ n => q.1.2 r,
          ((continuous_eval_const r).comp continuous_snd).comp continuous_subtype_val⟩
        map_base := fun _ => rfl
        comm := fun _ _ _ => rfl }
    exact app_adjointApp ev n p t⟩

/-- The collapse of a loop of the cone of the projection is homotopic to the adjoint boundary of
its image in the target. -/
theorem exists_collapse_turn (n : ℕ) :
    ∃ Φ : C(I × CofibreSpace (fibreProjection φ) n, FibreSpace φ (1 + n)),
      (∀ c, Φ (0, c) = coneCollapse (fibreProjection φ) n c) ∧
      (∀ c, Φ (1, c) = adjointBoundary φ n ((cofibreFibreDesc φ).app n c)) ∧
      ∀ w, Φ (w, coneTarget (fibreProjection φ) n (E.base n)) =
        (homotopyFibre φ).base (1 + n) := by
  let f : C((I × I) × I, ℝ) := ⟨fun q => sweep q.1.1 ((q.1.2 : ℝ) - 1 / 2) ((q.2 : ℝ) - 1 / 2),
    continuous_sweep (by fun_prop) (by fun_prop) (by fun_prop)⟩
  let g : C((I × I) × I, ℝ) := ⟨fun q => sweep q.1.1 ((q.2 : ℝ) - 1 / 2) (1 / 2 - (q.1.2 : ℝ)),
    continuous_sweep (by fun_prop) (by fun_prop) (by fun_prop)⟩
  have bottom : ∀ w s : I, OutsideUp (f ((w, s), 0)) (g ((w, s), 0)) := fun w s => by
    refine sweep_outsideUp (Or.inr (by norm_num)) (Or.inl (by norm_num)) (fun τ h₀ h₁ => ?_) w
    have hs := s.2.1
    have hs' := s.2.2
    rcases le_or_gt τ (15 / 32) with hτ | hτ
    · rcases le_or_gt (s : ℝ) (1 / 2) with h | h
      · by_cases hf : (1 - τ) * ((s : ℝ) - 1 / 2) + τ * (0 - 1 / 2) ≤ -(1 / 32)
        · left; rw [le_abs]; right; norm_num; nlinarith
        · right; push Not at hf; norm_num; nlinarith
      · right; norm_num; nlinarith
    · by_cases hg : 16 * ((1 - τ) * (0 - 1 / 2) + τ * (1 / 2 - (s : ℝ))) ≤ -(1 / 2)
      · exact Or.inr (by simpa using hg)
      · left
        push Not at hg
        rw [le_abs]; right; norm_num
        nlinarith
  have top : ∀ w s : I, OutsideDown (f ((w, s), 1)) (g ((w, s), 1)) := fun w s => by
    refine sweep_outsideDown (Or.inr (by norm_num)) (Or.inl (by norm_num)) (fun τ h₀ h₁ => ?_) w
    have hs := s.2.1
    have hs' := s.2.2
    by_cases hg : (1 / 32 : ℝ) ≤ (1 - τ) * (1 / 2) + τ * (1 / 2 - (s : ℝ))
    · right; norm_num; nlinarith
    · left
      push Not at hg
      have hp : 15 / 32 ≤ τ * (s : ℝ) := by linarith
      rw [le_abs]; left; norm_num
      nlinarith [sq_nonneg ((s : ℝ) - τ)]
  have first : ∀ w r : I, OutsideDown (f ((w, 0), r)) (g ((w, 0), r)) := fun w r => by
    refine sweep_outsideDown (Or.inl (by norm_num)) (Or.inr (by norm_num)) (fun τ h₀ h₁ => ?_) w
    have hr := r.2.1
    have hr' := r.2.2
    by_cases hg : (1 / 32 : ℝ) ≤ (1 - τ) * ((r : ℝ) - 1 / 2) + τ * (1 / 2)
    · right; norm_num; nlinarith
    · left
      push Not at hg
      rw [le_abs]; right; norm_num
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - τ by linarith) hr]
  have last : ∀ w r : I, OutsideUp (f ((w, 1), r)) (g ((w, 1), r)) := fun w r => by
    refine sweep_outsideUp (Or.inl (by norm_num)) (Or.inr (by norm_num)) (fun τ h₀ h₁ => ?_) w
    have hr := r.2.1
    have hr' := r.2.2
    by_cases hg : (1 - τ) * ((r : ℝ) - 1 / 2) + τ * (1 / 2 - 1) ≤ -(1 / 32)
    · right; norm_num; nlinarith
    · left
      push Not at hg
      rw [le_abs]; left; norm_num
      nlinarith [mul_nonneg h₀ hr]
  have corner₀ : ∀ w : I, 1 / 2 ≤ |f ((w, 0), 0)| := fun w =>
    (bottom w 0).elim id fun h => (first w 0).elim id fun h' => absurd h (by linarith)
  have corner₁ : ∀ w : I, 1 / 2 ≤ |f ((w, 1), 1)| := fun w =>
    (last w 1).elim id fun h => (top w 1).elim id fun h' => absurd h (by linarith)
  let cone : C(I × (I × FibreSpace φ n), FibreSpace φ (1 + n)) :=
    ⟨fun q => ⟨(E.adjointApp n q.2.2.1.1 (clamp (f ((q.1, q.2.1), 1))),
        ⟨fun r => F.adjointApp n (q.2.2.1.2 (clamp (g ((q.1, q.2.1), r))))
            (clamp (f ((q.1, q.2.1), r))),
          (F.continuous_adjointApp n).comp (((map_continuous _).comp (continuous_clamp.comp
            ((map_continuous g).comp (continuous_const.prodMk continuous_id)))).prodMk
            (continuous_clamp.comp ((map_continuous f).comp
              (continuous_const.prodMk continuous_id))))⟩),
        (bottom q.1 q.2.1).elim (fun h => adjointApp_ends n _ (clamp_end h)) fun h =>
          (congrArg (fun v => F.adjointApp n v _) ((congrArg q.2.2.1.2 (clamp_of_le h)).trans
            q.2.2.2.1)).trans (adjointApp_base n _),
        (top q.1 q.2.1).elim
          (fun h => (adjointApp_ends n _ (clamp_end h)).trans ((congrArg (φ.app (1 + n))
            (adjointApp_ends n _ (clamp_end h))).trans (φ.map_base (1 + n))).symm)
          fun h => (congrArg (fun v => F.adjointApp n v _)
            ((congrArg q.2.2.1.2 (clamp_of_ge h)).trans q.2.2.2.2)).trans
              (app_adjointApp φ n _ _).symm⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk ((E.continuous_adjointApp n).comp
        (((continuous_fst.comp continuous_subtype_val).comp
          (continuous_snd.comp continuous_snd)).prodMk (continuous_clamp.comp
            ((map_continuous f).comp ((continuous_fst.prodMk
              (continuous_fst.comp continuous_snd)).prodMk continuous_const))))) ?_) _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hq : Continuous fun z : (I × (I × FibreSpace φ n)) × I => ((z.1.1, z.1.2.1), z.2) :=
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
      exact (F.continuous_adjointApp n).comp
        ((((continuous_snd.comp continuous_subtype_val).comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst))).eval
            (continuous_clamp.comp ((map_continuous g).comp hq))).prodMk
          (continuous_clamp.comp ((map_continuous f).comp hq)))⟩
  let target : C(I × E.space n, FibreSpace φ (1 + n)) :=
    ⟨fun q => ⟨(E.adjointApp n q.2 (clamp (f ((q.1, 0), 1))),
        ⟨fun r => F.adjointApp n (φ.app n q.2) (clamp (f ((q.1, 0), r))),
          (F.continuous_adjointApp n).comp (continuous_const.prodMk
            (continuous_clamp.comp ((map_continuous f).comp
              (continuous_const.prodMk continuous_id))))⟩),
        adjointApp_ends n _ (clamp_end (corner₀ q.1)), (app_adjointApp φ n _ _).symm⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk ((E.continuous_adjointApp n).comp
        (continuous_snd.prodMk (continuous_clamp.comp ((map_continuous f).comp
          ((continuous_fst.prodMk continuous_const).prodMk continuous_const))))) ?_) _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (F.continuous_adjointApp n).comp
        (((φ.app n).continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_clamp.comp ((map_continuous f).comp
            (((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
              continuous_snd))))⟩
  have ht : ∀ w, target (w, E.base n) = (homotopyFibre φ).base (1 + n) := fun w =>
    Subtype.ext (Prod.ext (adjointApp_base n _) (ContinuousMap.ext fun r =>
      (congrArg (fun v => F.adjointApp n v _) (φ.map_base n)).trans (adjointApp_base n _)))
  let Φ : I × CofibreSpace (fibreProjection φ) n → FibreSpace φ (1 + n) := fun q =>
    Quot.lift (Sum.elim (fun z => cone (q.1, z)) fun x => target (q.1, x)) (by
      rintro _ _ (p | p | s)
      · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun r => ?_))
        rcases first q.1 r with h | h
        · exact (adjointApp_ends n _ (clamp_end h)).trans (adjointApp_ends n _ (clamp_end h)).symm
        · exact congrArg (fun v => F.adjointApp n v _)
            ((congrArg (show FibreSpace φ n from p).1.2 (clamp_of_ge h)).trans
              (show FibreSpace φ n from p).2.2)
      · refine Eq.trans ?_ (ht q.1).symm
        refine Subtype.ext (Prod.ext (adjointApp_ends n _ (clamp_end (corner₁ q.1)))
          (ContinuousMap.ext fun r => ?_))
        rcases last q.1 r with h | h
        · exact adjointApp_ends n _ (clamp_end h)
        · exact (congrArg (fun v => F.adjointApp n v _)
            ((congrArg (show FibreSpace φ n from p).1.2 (clamp_of_le h)).trans
              (show FibreSpace φ n from p).2.1)).trans (adjointApp_base n _)
      · refine Eq.trans ?_ (ht q.1).symm
        exact Subtype.ext (Prod.ext (adjointApp_base n _)
          (ContinuousMap.ext fun r => adjointApp_base n _))) q.2
  refine ⟨⟨Φ, continuous_of_cofibre cone.continuous target.continuous⟩, fun c => ?_, fun c => ?_,
    ht⟩
  · induction c using cofibre_induction with
    | cone s p =>
      refine Eq.trans ?_ (coneCollapse_coneMap (fibreProjection φ) s p).symm
      obtain ⟨e₁, e₂⟩ := adjointApp_homotopyFibre φ (n := n) p s
      refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun r => ?_))
      · refine Eq.trans ?_ e₁.symm
        show E.adjointApp n _ (clamp (sweep 0 _ _)) = _
        rw [sweep_zero, clamp_sub]
      · refine Eq.trans ?_ (e₂ r).symm
        show F.adjointApp n ((show FibreSpace φ n from p).1.2 (clamp (sweep 0 _ _)))
          (clamp (sweep 0 _ _)) = _
        rw [sweep_zero, sweep_zero, clamp_sub, clamp_sub]
    | target x =>
      refine Eq.trans ?_ (coneCollapse_coneTarget (fibreProjection φ) x).symm
      refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun r => ?_))
      · show E.adjointApp n x (clamp (sweep 0 _ _)) = E.base (1 + n)
        rw [sweep_zero, clamp_sub]
        exact adjointApp_ends n x (.inl rfl)
      · show F.adjointApp n (φ.app n x) (clamp (sweep 0 _ _)) = F.base (1 + n)
        rw [sweep_zero, clamp_sub]
        exact adjointApp_ends n _ (.inl rfl)
  · induction c using cofibre_induction with
    | cone s p =>
      refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun r => ?_))
      · show E.adjointApp n _ (clamp (sweep 1 _ _)) = E.base (1 + n)
        rw [sweep_one, clamp_sub]
        exact adjointApp_ends n _ (.inr rfl)
      · show F.adjointApp n ((show FibreSpace φ n from p).1.2 (clamp (sweep 1 _ _)))
          (clamp (sweep 1 _ _)) = F.adjointApp n ((show FibreSpace φ n from p).1.2 (σ s)) r
        rw [sweep_one, sweep_one, clamp_sub,
          show 1 / 2 - (s : ℝ) = ((σ s : I) : ℝ) - 1 / 2 by rw [unitInterval.coe_symm_eq]; ring,
          clamp_sub]
    | target x =>
      refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun r => ?_))
      · show E.adjointApp n x (clamp (sweep 1 _ _)) = E.base (1 + n)
        rw [sweep_one, clamp_sub]
        exact adjointApp_ends n x (.inr rfl)
      · show F.adjointApp n (φ.app n x) (clamp (sweep 1 _ _)) = F.adjointApp n (φ.app n x) r
        rw [sweep_one, clamp_sub]

/-- The boundary of a class of the cone of the projection with trivial image in the target is
trivial. -/
theorem cofibreBoundary_eq_zero_of_cofibreFibreDesc {k : ℤ}
    (c : (cofibre (fibreProjection φ)).StableHomotopyGroup k)
    (hc : stableHomotopyMap (cofibreFibreDesc φ) k c = 0) :
    cofibreBoundary (fibreProjection φ) k c = 0 := by
  obtain ⟨n, m, h, l, rfl, hl⟩ := exists_null_stage _ hc
  rw [cofibreBoundary_mk]
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦb⟩ := exists_collapse_turn φ n
  obtain ⟨H⟩ := hl
  let g : Ω^ (Fin (m + 1)) ((homotopyFibre φ).space (1 + n)) ((homotopyFibre φ).base (1 + n)) :=
    ⟨(adjointBoundary φ n).comp (mapLoop (cofibreFibreDesc φ) l).1, fun y hy =>
      (congrArg (adjointBoundary φ n) ((mapLoop (cofibreFibreDesc φ) l).2 y hy)).trans
        (adjointBoundary_base φ)⟩
  have turn : GenLoop.Homotopic (collapseLoop (fibreProjection φ) l) g :=
    ⟨⟨⟨⟨fun q => Φ (q.1, l q.2), Φ.continuous.comp
      (continuous_fst.prodMk (l.1.continuous.comp continuous_snd))⟩,
      fun y => hΦ₀ _, fun y => hΦ₁ _⟩,
      fun w y hy => by
        refine Eq.trans ?_ ((collapseLoop (fibreProjection φ) l).2 y hy).symm
        exact (congrArg (fun c => Φ (w, c)) (l.2 y hy)).trans (hΦb w)⟩⟩
  have null : GenLoop.Homotopic g GenLoop.const :=
    ⟨⟨⟨⟨fun q => adjointBoundary φ n (H q), (adjointBoundary φ n).continuous.comp
      (map_continuous H)⟩,
      fun y => congrArg (adjointBoundary φ n) (H.apply_zero y),
      fun y => (congrArg (adjointBoundary φ n) (H.apply_one y)).trans (adjointBoundary_base φ)⟩,
      fun w y hy => congrArg (adjointBoundary φ n) (H.eq_fst w hy)⟩⟩
  exact (Quot.sound (Step.homotopic h
    (show GenLoop.Homotopic (collapseLoop (fibreProjection φ) l) GenLoop.const from
      turn.trans null))).trans (mk_const_eq h _)

/-- The cone of the projection of the homotopy fibre is stably equivalent to the target. -/
theorem cofibreFibreDesc_mem : stableEquivalences (cofibreFibreDesc φ) := by
  intro k
  let p : (cofibre (fibreProjection φ)).StableHomotopyGroup k →+ F.StableHomotopyGroup k :=
    stableHomotopyHom (cofibreFibreDesc φ) k
  refine ⟨(injective_iff_map_eq_zero p).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨e, rfl⟩ := exists_cofibreInclusion_eq_of_boundary_eq_zero _ c
      (cofibreBoundary_eq_zero_of_cofibreFibreDesc φ c hc)
    obtain ⟨d, rfl⟩ := exists_fibreProjection_eq φ e (n := (-k).toNat) (m := k.toNat) (by omega)
      (by
        refine Eq.trans ?_ hc
        show _ =
          stableHomotopyMap (cofibreFibreDesc φ) k (stableHomotopyMap (cofibreInclusion _) k e)
        rw [← Function.comp_apply (f := stableHomotopyMap (cofibreFibreDesc φ) k),
          ← stableHomotopyMap_comp, cofibreInclusion_cofibreFibreDesc])
    exact (exact_map_cofibreInclusion (fibreProjection φ) k _).2 ⟨d, rfl⟩
  · obtain ⟨N, M, h, f⟩ := c
    refine ⟨.mk ⟨N + 1, M + 1, by push_cast; omega, targetConeLoop φ f⟩, ?_⟩
    show StableHomotopyGroup.mk (⟨N + 1, M + 1, _, mapLoop (cofibreFibreDesc φ)
      (targetConeLoop φ f)⟩ : F.Representative k) = StableHomotopyGroup.mk ⟨N, M, h, f⟩
    rw [mapLoop_targetConeLoop]
    exact (Quot.sound (Step.suspend (⟨N, M, h, f⟩ : F.Representative k))).symm

end Spectrum

end StableHomotopy

end Canon

end
