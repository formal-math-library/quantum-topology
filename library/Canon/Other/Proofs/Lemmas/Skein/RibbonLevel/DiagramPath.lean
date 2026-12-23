import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Legs
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.RowRealisation

/-!
# Continuous paths of diagrams seen in space

An isotopy of diagrams over the plane is seen in space as a family of framed circles, framed arcs
and squares, continuous in the time together with velocities and differentials. Such paths can be
run backwards and one after the other, so that every isotopy gives one.

## Main definitions

* `Canon.Skein.RibbonLevel.Fits`: curves and squares are those of a diagram, up to numbering.
* `Canon.Skein.RibbonLevel.DiagramPath`: paths of diagrams that start at a given one.

## Main statements

* `Canon.Skein.RibbonLevel.exists_diagramPath`
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

universe u v

open RibbonTangle (Space)

/-- A framed point of space as a pair. -/
def spaceData (b : TangentBundle (𝓡 3) Space) : Point × Point := (b.proj, b.2)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane}

/-- The curves and squares are, up to the numbering, those of `U` seen in space, with the colours
and labels of `T`. -/
def Fits (T U : SkeinDiagram X Y) (loop : Fin T.graph.numLoops → ℝ → Point × Point)
    (edge : Fin T.graph.numEdges → ℝ → Point × Point)
    (square : Fin T.graph.numCoupons → ℝ × ℝ → Point) : Prop :=
  ∃ (eL : Fin T.graph.numLoops ≃ Fin U.graph.numLoops)
    (eE : Fin T.graph.numEdges ≃ Fin U.graph.numEdges)
    (eC : Fin T.graph.numCoupons ≃ Fin U.graph.numCoupons),
    (∀ i, U.graph.loopColour (eL i) = T.graph.loopColour i) ∧
    (∀ i, U.graph.edgeColour (eE i) = T.graph.edgeColour i) ∧
    (∀ c, U.graph.label (eC c) = T.graph.label c) ∧
    (∀ i t, spaceData ((cubeTangle U).loop (eL i) t) = loop i t) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, spaceData ((cubeTangle U).edge (eE i) t) = edge i t) ∧
    ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (cubeTangle U).coupon (eC c) p = square c p

variable (T : SkeinDiagram X Y)

/-- A path of diagrams seen in space that starts at `T`, continuous with velocities and
differentials. -/
structure DiagramPath where
  /-- The circles. -/
  loop : Fin T.graph.numLoops → ℝ → ℝ → Point × Point
  /-- The velocities of the circles. -/
  loopVelocity : Fin T.graph.numLoops → ℝ → ℝ → Point
  /-- The arcs. -/
  edge : Fin T.graph.numEdges → TimedArc ℝ
  /-- The squares. -/
  square : Fin T.graph.numCoupons → ℝ → ℝ × ℝ → Point
  /-- Their differentials. -/
  squareDeriv : Fin T.graph.numCoupons → ℝ → ℝ × ℝ → ℝ × ℝ →L[ℝ] Point
  continuous_loop : ∀ i, Continuous fun p : ℝ × ℝ => loop i p.1 p.2
  continuous_loopVelocity : ∀ i, Continuous fun p : ℝ × ℝ => loopVelocity i p.1 p.2
  hasDerivAt_loop : ∀ i s t, HasDerivAt (fun u => (loop i s u).1) (loopVelocity i s t) t
  continuous_square : ∀ c, Continuous fun p : ℝ × (ℝ × ℝ) => square c p.1 p.2
  continuous_squareDeriv : ∀ c, Continuous fun p : ℝ × (ℝ × ℝ) => squareDeriv c p.1 p.2
  hasFDerivAt_square : ∀ c s q, HasFDerivAt (square c s) (squareDeriv c s q) q
  isDiagram : ∀ s, ∃ U, Fits T U (loop · s) (fun i => (edge i).curve s) (square · s)
  loop_zero : ∀ i t, loop i 0 t = spaceData ((cubeTangle T).loop i t)
  edge_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (edge i).curve 0 t = spaceData ((cubeTangle T).edge i t)
  square_zero : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, square c 0 p = (cubeTangle T).coupon c p

variable {T}

/-- The path finishes at `U`. -/
def DiagramPath.EndsAt (P : DiagramPath T) (U : SkeinDiagram X Y) : Prop :=
  Fits T U (P.loop · 1) (fun i => (P.edge i).curve 1) (P.square · 1)

lemma fits_self : Fits T T (fun i t => spaceData ((cubeTangle T).loop i t))
    (fun i t => spaceData ((cubeTangle T).edge i t)) fun c p => (cubeTangle T).coupon c p :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma Fits.congr {U : SkeinDiagram X Y} {loop loop'} {edge edge'} {square square'}
    (h : Fits T U loop edge square) (hL : ∀ i t, loop i t = loop' i t)
    (hE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge i t = edge' i t)
    (hC : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, square c p = square' c p) :
    Fits T U loop' edge' square' := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨eL, eE, eC, h1, h2, h3, fun i t => (h4 i t).trans (hL i t),
    fun i t ht => (h5 i t ht).trans (hE i t ht), fun c p hp => (h6 c p hp).trans (hC c p hp)⟩

/-- Differentials of functions that agree on the unit square agree on it. -/
lemma fderiv_eq_of_eqOn {f g : ℝ × ℝ → Point} {f' g' : ℝ × ℝ →L[ℝ] Point} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p)
    (h : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, f q = g q) : f' = g' := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) p := by
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, show (1 : ℝ × ℝ) = ((1 : ℝ), (1 : ℝ))
      from rfl, ← Icc_prod_Icc] at hp ⊢
    exact (uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc one_pos) p hp
  exact hu.eq hf.hasFDerivWithinAt (hg.hasFDerivWithinAt.congr h (h p hp))

section Analysis

variable {F : ℝ × ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)} {S : Set (ℝ × ℝ)}

lemma contDiffOn_spaceData (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞ F S) :
    ContDiffOn ℝ ∞ (fun p => spaceData
      (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) RibbonGraphCategory.cubePoint (F p))) S :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiff_tangentBundleModelSpaceHomeomorph
    (I := 𝓘(ℝ, Space)) (n := ∞)).comp_contMDiffOn
      ((contMDiff_cubePoint.contMDiff_tangentMap (by simp)).comp_contMDiffOn hF))

lemma contDiff_spaceData (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞ F) :
    ContDiff ℝ ∞ (fun p => spaceData
      (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) RibbonGraphCategory.cubePoint (F p))) :=
  contDiffOn_univ.1 (contDiffOn_spaceData hF.contMDiffOn)

lemma hasFDerivAt_slice {s : ℝ} {q : ℝ × ℝ} {f : ℝ × (ℝ × ℝ) → Point} (hf : ContDiff ℝ ∞ f) :
    HasFDerivAt (fun x => f (s, x))
      ((fderiv ℝ f (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) q :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp q (hasFDerivAt_prodMk_right s q)

end Analysis

/-- The arcs of a smooth family. -/
def timedArcOfSmooth (f : ℝ × ℝ → Point × Point) (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 1)) :
    TimedArc ℝ where
  curve s t := f (s, t)
  velocity s t := fderivWithin ℝ (fun p => (f p).1) (univ ×ˢ Icc 0 1) (s, t) (0, 1)
  continuous_curve := hf.continuousOn
  continuous_velocity :=
    (hf.fst.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc one_pos))
      (by simp)).clm_apply continuousOn_const
  hasDerivWithinAt s t ht :=
    ((hf.fst.differentiableOn (by simp) _ ⟨trivial, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).hasDerivWithinAt fun _ hu => ⟨trivial, hu⟩)

/-- A step of isotopy is a path. -/
lemma exists_diagramPath_of_step {T' : SkeinDiagram X Y} (h : T.IsotopyStep T') :
    ∃ P : DiagramPath T, P.EndsAt T' := by
  obtain ⟨loop, edge, coupon, hl, he, hc, hU, h0l, h0e, h0c, h1⟩ := h
  set L := fun i (p : ℝ × ℝ) => spaceData
    (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) RibbonGraphCategory.cubePoint (loop i p))
  have hL : ∀ i, ContDiff ℝ ∞ (L i) := fun i => contDiff_spaceData (hl i)
  have hC : ∀ c, ContDiff ℝ ∞ (RibbonGraphCategory.cubePoint ∘ coupon c) := fun c =>
    contMDiff_iff_contDiff.1 (contMDiff_cubePoint.comp (hc c))
  have hfit : ∀ (s : ℝ) (U : SkeinDiagram X Y),
      U.graph.HasPieces T.graph (fun i t => loop i (s, t)) (fun i t => edge i (s, t))
        (fun c p => coupon c (s, p)) →
      Fits T U (fun i t => L i (s, t)) (fun i t => spaceData (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
          RibbonGraphCategory.cubePoint (edge i (s, t))))
        fun c p => RibbonGraphCategory.cubePoint (coupon c (s, p)) := by
    rintro s U ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩
    refine ⟨eL, eE, eC, h1, h2, h3, fun i t => ?_, fun i t ht => ?_, fun c p hp => ?_⟩
    · simp [cubeTangle, EmbeddedRibbonGraph.map, L, h4]
    · simp [cubeTangle, EmbeddedRibbonGraph.map, h5 i t ht]
    · simp [cubeTangle, EmbeddedRibbonGraph.map, h6 c p hp]
  refine ⟨{
    loop := fun i s t => L i (s, t)
    loopVelocity := fun i s t => fderiv ℝ (fun p => (L i p).1) (s, t) (0, 1)
    edge := fun i => timedArcOfSmooth _ (contDiffOn_spaceData (he i))
    square := fun c s q => RibbonGraphCategory.cubePoint (coupon c (s, q))
    squareDeriv := fun c s q => (fderiv ℝ (RibbonGraphCategory.cubePoint ∘ coupon c) (s, q)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
    continuous_loop := fun i => (hL i).continuous
    continuous_loopVelocity := fun i =>
      ((hL i).fst.continuous_fderiv (by simp)).clm_apply continuous_const
    hasDerivAt_loop := fun i s t =>
      ((hL i).fst.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    continuous_square := fun c => (hC c).continuous
    continuous_squareDeriv := fun c =>
      ((hC c).continuous_fderiv (by simp)).clm_comp continuous_const
    hasFDerivAt_square := fun c s q => hasFDerivAt_slice (hC c)
    isDiagram := fun s => let ⟨U, hU⟩ := hU s; ⟨U, hfit s U hU⟩
    loop_zero := fun i t => by simp [cubeTangle, EmbeddedRibbonGraph.map, L, h0l]
    edge_zero := fun i t ht => by
      simp [cubeTangle, EmbeddedRibbonGraph.map, timedArcOfSmooth, h0e i t ht]
    square_zero := fun c p hp => by
      simp [cubeTangle, EmbeddedRibbonGraph.map, h0c c p hp] }, hfit 1 T' h1⟩

namespace TimedArc

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- A family of arcs read along a map of parameters. -/
@[simps]
def comap (f : TimedArc A) (g : B → A) (hg : Continuous g) : TimedArc B where
  curve b := f.curve (g b)
  velocity b := f.velocity (g b)
  continuous_curve := f.continuous_curve.comp
    ((hg.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ hp => ⟨trivial, hp.2⟩
  continuous_velocity := f.continuous_velocity.comp
    ((hg.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ hp => ⟨trivial, hp.2⟩
  hasDerivWithinAt b := f.hasDerivWithinAt (g b)

/-- Families that agree at the junction of two stretches of time have one velocity there. -/
lemma velocity_eq_of_eqOn {f : TimedArc A} {g : TimedArc B} {a : A} {b : B}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f.curve a t = g.curve b t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f.velocity a t = g.velocity b t := by
  rw [← f.derivWithin_eq a ht, ← g.derivWithin_eq b ht]
  exact derivWithin_congr (fun u hu => congrArg Prod.fst (h u hu)) (congrArg Prod.fst (h t ht))

/-- One family up to the time `1 / 2`, the other one after it. -/
def append (f g : TimedArc ℝ) (h : ∀ t ∈ Icc (0 : ℝ) 1, f.curve 1 t = g.curve 0 t) :
    TimedArc ℝ where
  curve s t := if s ≤ 1 / 2 then f.curve (2 * s) t else g.curve (2 * s - 1) t
  velocity s t := if s ≤ 1 / 2 then f.velocity (2 * s) t else g.velocity (2 * s - 1) t
  continuous_curve := by
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · obtain ⟨hp, hf⟩ := hp
      have : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hf
      rw [this]
      norm_num
      exact h _ hp.2
    · exact (f.continuous_curve.comp (f := fun p : ℝ × ℝ => (2 * p.1, p.2)) (by fun_prop)
        fun p hp => ⟨trivial, hp.1.2⟩)
    · exact (g.continuous_curve.comp (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (by fun_prop)
        fun p hp => ⟨trivial, hp.1.2⟩)
  continuous_velocity := by
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · obtain ⟨hp, hf⟩ := hp
      have : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hf
      rw [this]
      norm_num
      exact velocity_eq_of_eqOn h hp.2
    · exact (f.continuous_velocity.comp (f := fun p : ℝ × ℝ => (2 * p.1, p.2)) (by fun_prop)
        fun p hp => ⟨trivial, hp.1.2⟩)
    · exact (g.continuous_velocity.comp (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (by fun_prop)
        fun p hp => ⟨trivial, hp.1.2⟩)
  hasDerivWithinAt s t ht := by
    split_ifs
    · exact f.hasDerivWithinAt _ t ht
    · exact g.hasDerivWithinAt _ t ht

end TimedArc

/-- Paths can be run backwards. -/
lemma DiagramPath.exists_reverse (P : DiagramPath T) {T' : SkeinDiagram X Y} (h : P.EndsAt T') :
    ∃ Q : DiagramPath T', Q.EndsAt T := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id h
  have hg : Continuous fun s : ℝ => 1 - s := by fun_prop
  have hfit : ∀ s U, Fits T U (P.loop · s) (fun i => (P.edge i).curve s) (P.square · s) →
      Fits T' U (fun i => P.loop (eL.symm i) s) (fun i => (P.edge (eE.symm i)).curve s)
        (fun c => P.square (eC.symm c) s) := by
    rintro s U ⟨fL, fE, fC, g1, g2, g3, g4, g5, g6⟩
    refine ⟨eL.symm.trans fL, eE.symm.trans fE, eC.symm.trans fC,
      fun i => (g1 _).trans ((h1 _).symm.trans (by simp)),
      fun i => (g2 _).trans ((h2 _).symm.trans (by simp)),
      fun c => (g3 _).trans ((h3 _).symm.trans (by simp)),
      fun i t => g4 _ t, fun i t ht => g5 _ t ht, fun c p hp => g6 _ p hp⟩
  refine ⟨{
    loop := fun i s => P.loop (eL.symm i) (1 - s)
    loopVelocity := fun i s => P.loopVelocity (eL.symm i) (1 - s)
    edge := fun i => (P.edge (eE.symm i)).comap _ hg
    square := fun c s => P.square (eC.symm c) (1 - s)
    squareDeriv := fun c s => P.squareDeriv (eC.symm c) (1 - s)
    continuous_loop := fun i => (P.continuous_loop _).comp
      (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (by fun_prop)
    continuous_loopVelocity := fun i => (P.continuous_loopVelocity _).comp
      (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (by fun_prop)
    hasDerivAt_loop := fun i s t => P.hasDerivAt_loop _ _ t
    continuous_square := fun c => (P.continuous_square _).comp
      (f := fun p : ℝ × (ℝ × ℝ) => (1 - p.1, p.2)) (by fun_prop)
    continuous_squareDeriv := fun c => (P.continuous_squareDeriv _).comp
      (f := fun p : ℝ × (ℝ × ℝ) => (1 - p.1, p.2)) (by fun_prop)
    hasFDerivAt_square := fun c s q => P.hasFDerivAt_square _ _ q
    isDiagram := fun s => let ⟨U, hU⟩ := P.isDiagram (1 - s); ⟨U, hfit _ U hU⟩
    loop_zero := fun i t => by simpa using (h4 (eL.symm i) t).symm
    edge_zero := fun i t ht => by simpa using (h5 (eE.symm i) t ht).symm
    square_zero := fun c p hp => by simpa using (h6 (eC.symm c) p hp).symm }, ?_⟩
  refine (hfit 0 T (fits_self.congr (fun i t => (P.loop_zero i t).symm)
    (fun i t ht => (P.edge_zero i t ht).symm) fun c p hp => (P.square_zero c p hp).symm)).congr
      (fun i t => by simp) (fun i t ht => by simp) (fun c p hp => by simp)

/-- Paths can be run one after the other. -/
lemma DiagramPath.exists_append (P : DiagramPath T) {T' T'' : SkeinDiagram X Y}
    (h : P.EndsAt T') (Q : DiagramPath T') (h' : Q.EndsAt T'') :
    ∃ R : DiagramPath T, R.EndsAt T'' := by
  classical
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id h
  have jL : ∀ i t, P.loop i 1 t = Q.loop (eL i) 0 t := fun i t =>
    (h4 i t).symm.trans (Q.loop_zero _ t).symm
  have jE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (P.edge i).curve 1 t = (Q.edge (eE i)).curve 0 t :=
    fun i t ht => (h5 i t ht).symm.trans (Q.edge_zero _ t ht).symm
  have jC : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, P.square c 1 p = Q.square (eC c) 0 p :=
    fun c p hp => (h6 c p hp).symm.trans (Q.square_zero _ p hp).symm
  -- the second path, its squares corrected outside the unit square
  let S : Fin T.graph.numCoupons → ℝ → ℝ × ℝ → Point := fun c s q =>
    Q.square (eC c) s q + (P.square c 1 q - Q.square (eC c) 0 q)
  let S' : Fin T.graph.numCoupons → ℝ → ℝ × ℝ → ℝ × ℝ →L[ℝ] Point := fun c s q =>
    Q.squareDeriv (eC c) s q + (P.squareDeriv c 1 q - Q.squareDeriv (eC c) 0 q)
  have hS : ∀ c, Continuous (fun p : ℝ × (ℝ × ℝ) => S c p.1 p.2) := fun c =>
    (Q.continuous_square _).add
      (((P.continuous_square c).comp (f := fun p : ℝ × (ℝ × ℝ) => ((1 : ℝ), p.2)) (by fun_prop)).sub
        ((Q.continuous_square _).comp (f := fun p : ℝ × (ℝ × ℝ) => ((0 : ℝ), p.2)) (by fun_prop)))
  have hS' : ∀ c, Continuous (fun p : ℝ × (ℝ × ℝ) => S' c p.1 p.2) := fun c =>
    (Q.continuous_squareDeriv _).add (((P.continuous_squareDeriv c).comp
      (f := fun p : ℝ × (ℝ × ℝ) => ((1 : ℝ), p.2)) (by fun_prop)).sub
        ((Q.continuous_squareDeriv _).comp
          (f := fun p : ℝ × (ℝ × ℝ) => ((0 : ℝ), p.2)) (by fun_prop)))
  have hfit : ∀ s U, Fits T' U (Q.loop · s) (fun i => (Q.edge i).curve s) (Q.square · s) →
      Fits T U (fun i => Q.loop (eL i) s) (fun i => (Q.edge (eE i)).curve s) (fun c => S c s) := by
    rintro s U ⟨fL, fE, fC, g1, g2, g3, g4, g5, g6⟩
    refine ⟨eL.trans fL, eE.trans fE, eC.trans fC, fun i => (g1 _).trans (h1 i),
      fun i => (g2 _).trans (h2 i), fun c => (g3 _).trans (h3 c), fun i t => g4 _ t,
      fun i t ht => g5 _ t ht, fun c p hp => ?_⟩
    simp [S, jC c p hp, g6 _ p hp]
  refine ⟨{
    loop := fun i s t => if s ≤ 1 / 2 then P.loop i (2 * s) t else Q.loop (eL i) (2 * s - 1) t
    loopVelocity := fun i s t => if s ≤ 1 / 2 then P.loopVelocity i (2 * s) t
      else Q.loopVelocity (eL i) (2 * s - 1) t
    edge := fun i => (P.edge i).append (Q.edge (eE i)) (jE i)
    square := fun c s q => if s ≤ 1 / 2 then P.square c (2 * s) q else S c (2 * s - 1) q
    squareDeriv := fun c s q => if s ≤ 1 / 2 then P.squareDeriv c (2 * s) q
      else S' c (2 * s - 1) q
    continuous_loop := fun i => ?_
    continuous_loopVelocity := fun i => ?_
    hasDerivAt_loop := fun i s t => ?_
    continuous_square := fun c => ?_
    continuous_squareDeriv := fun c => ?_
    hasFDerivAt_square := fun c s q => ?_
    isDiagram := fun s => ?_
    loop_zero := fun i t => by simp [P.loop_zero]
    edge_zero := fun i t ht => by simp [TimedArc.append, P.edge_zero i t ht]
    square_zero := fun c p hp => by simp [P.square_zero c p hp] }, ?_⟩
  · refine Continuous.if_le ((P.continuous_loop i).comp
      (f := fun p : ℝ × ℝ => (2 * p.1, p.2)) (by fun_prop)) ((Q.continuous_loop _).comp
      (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (by fun_prop)) continuous_fst continuous_const
      fun p hp => ?_
    simp [hp, jL]
  · refine Continuous.if_le ((P.continuous_loopVelocity i).comp
      (f := fun p : ℝ × ℝ => (2 * p.1, p.2)) (by fun_prop)) ((Q.continuous_loopVelocity _).comp
      (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (by fun_prop)) continuous_fst continuous_const
      fun p hp => ?_
    have := (P.hasDerivAt_loop i 1 p.2).unique
      (f₁' := Q.loopVelocity (eL i) 0 p.2) (by simpa only [jL] using Q.hasDerivAt_loop (eL i) 0 p.2)
    simp [hp, this]
  · split_ifs
    · exact P.hasDerivAt_loop _ _ t
    · exact Q.hasDerivAt_loop _ _ t
  · refine Continuous.if_le ((P.continuous_square c).comp
      (f := fun p : ℝ × (ℝ × ℝ) => (2 * p.1, p.2)) (by fun_prop)) ((hS c).comp
      (f := fun p : ℝ × (ℝ × ℝ) => (2 * p.1 - 1, p.2)) (by fun_prop)) continuous_fst
      continuous_const fun p hp => ?_
    simp [hp, S]
  · refine Continuous.if_le ((P.continuous_squareDeriv c).comp
      (f := fun p : ℝ × (ℝ × ℝ) => (2 * p.1, p.2)) (by fun_prop)) ((hS' c).comp
      (f := fun p : ℝ × (ℝ × ℝ) => (2 * p.1 - 1, p.2)) (by fun_prop)) continuous_fst
      continuous_const fun p hp => ?_
    simp [hp, S']
  · split_ifs
    · exact P.hasFDerivAt_square c _ q
    · exact (Q.hasFDerivAt_square _ _ q).add
        ((P.hasFDerivAt_square c 1 q).sub (Q.hasFDerivAt_square _ 0 q))
  · by_cases hs : s ≤ 1 / 2
    · obtain ⟨U, hU⟩ := P.isDiagram (2 * s)
      exact ⟨U, by simpa only [TimedArc.append, if_pos hs] using hU⟩
    · obtain ⟨U, hU⟩ := Q.isDiagram (2 * s - 1)
      exact ⟨U, by simpa only [TimedArc.append, if_neg hs] using hfit _ U hU⟩
  · have := hfit 1 T'' h'
    norm_num [DiagramPath.EndsAt, TimedArc.append]
    exact this

variable (T) in
lemma exists_diagramPath_refl : ∃ P : DiagramPath T, P.EndsAt T := by
  refine exists_diagramPath_of_step (T' := T) ?_
  exact ⟨fun i p => T.graph.loop i p.2, fun i p => T.graph.edge i p.2,
    fun c p => T.graph.coupon c p.2,
    fun i => (T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
    fun i => (T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
    fun c => (T.graph.smooth_coupon c).comp contDiff_snd.contMDiff,
    fun _ => ⟨T, EmbeddedRibbonGraph.hasPieces_self _⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, EmbeddedRibbonGraph.hasPieces_self _⟩

/-- Isotopic diagrams are joined by a path. -/
theorem exists_diagramPath {T' : SkeinDiagram X Y} (h : T.IsIsotopic T') :
    ∃ P : DiagramPath T, P.EndsAt T' := by
  induction h with
  | rel x y h => exact exists_diagramPath_of_step h
  | refl x => exact exists_diagramPath_refl x
  | symm x y _ ih =>
    obtain ⟨P, hP⟩ := ih
    exact P.exists_reverse hP
  | trans x y z _ _ ih ih' =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := ih'
    exact P.exists_append hP Q hQ

end Canon.Skein.RibbonLevel

end
