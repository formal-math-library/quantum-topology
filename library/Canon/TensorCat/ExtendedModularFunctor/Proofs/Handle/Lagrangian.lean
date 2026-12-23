/-
A handle cobordism carries each Lagrangian subspace to the other.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Basic
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Square
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# The Lagrangian subspaces across a handle

The space of a handle maps to the pinched surface by forgetting the height.  The two ends go by
the pinching and by the collapse, and the map is surjective on first cohomology: the space deforms
onto a copy of the pinched surface, the bottom with the two caps drawn out to the arc.

## Main results

* `BordismPresentation.ModularFunctor.exists_pinchMap`: the map to the pinched surface.
* `BordismPresentation.ModularFunctor.carried_lagrangian_eq_of_quotient`: the equations for a
  bordism with the identifications of a handle.
* `BordismPresentation.ModularFunctor.IsHandle.carriesLagrangians`.
-/

open scoped Manifold ContDiff unitInterval
open AlgebraicTopology BordismB BordismB.ParametrizedSurface Metric Set Function Topology
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index}

/-- **A quotient of the cylinder with the identifications of a handle maps to the pinched
surface** by forgetting the height, and surjectively on first cohomology. -/
theorem exists_pinchMap (hab : a ≠ b) (X : SmoothModel S) {N : ClosedOrientedManifold 2}
    (B : BordismB X.surface N) (q : X.surface.carrier × ℝ → B.carrier)
    (hqc : ContinuousOn q (univ ×ˢ Icc 0 1)) (hqs : SurjOn q (univ ×ˢ Icc 0 1) univ)
    (hiff : ∀ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
      ∀ p' ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
        q p = q p' ↔ p = p' ∨
          p.2 = 1 ∧ p'.2 = 1 ∧ (CapPair X a b p.1 p'.1 ∨ CapPair X a b p'.1 p.1))
    (hbot : ∀ x, q (x, 0) = B.inEnd x) :
    ∃ ρ : C(B.carrier, S.Pinched a b),
      (∀ y, ρ (B.inEnd (X.homeo y)) = S.pinch a b y) ∧
      (∀ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
        ρ (q p) = S.pinch a b (X.homeo.symm p.1)) ∧
      Surjective (singularCohomologyB.map ℝ ℝ 1 ρ) := by
  classical
  set K : Set (X.surface.carrier × ℝ) := univ ×ˢ Icc 0 1 with hKdef
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hsurj : Surjective fun p : K => q p := fun w => by
    obtain ⟨p, hp, rfl⟩ := hqs (mem_univ w)
    exact ⟨⟨p, hp⟩, rfl⟩
  have hquot : IsQuotientMap fun p : K => q p :=
    (hqc.domRestrict.isClosedMap).isQuotientMap hqc.domRestrict hsurj
  -- the map to the pinched surface
  let π : X.surface.carrier → S.Pinched a b := fun x => S.pinch a b (X.homeo.symm x)
  have hπdisc : ∀ (i : S.index) z, π (X.disc i z) = S.pinch a b (S.disc i z) := fun i z =>
    congrArg (S.pinch a b) (X.homeo.symm_apply_apply _)
  have hwell : ∀ p p' : K, q p = q p' → π p.1.1 = π p'.1.1 := by
    intro p p' e
    rcases (hiff p p.2 p' p'.2).1 e with e | ⟨-, -, e | e⟩
    · rw [e]
    all_goals
      obtain ⟨z, hz, ea, eb⟩ := e
      rw [ea, eb, hπdisc, hπdisc]
      have hz' : seamReflection z ∈ closedBall (0 : ℂ) 1 := by
        simpa [seamReflection] using hz
      first
        | exact pinch_eq_of_mem (.inl (mem_image_of_mem _ hz)) (.inr (mem_image_of_mem _ hz'))
        | exact pinch_eq_of_mem (.inr (mem_image_of_mem _ hz')) (.inl (mem_image_of_mem _ hz))
  let ρf : B.carrier → S.Pinched a b := fun w => π (surjInv hsurj w).1.1
  have hρ : ∀ p ∈ K, ρf (q p) = π p.1 := fun p hp =>
    hwell _ ⟨p, hp⟩ (surjInv_eq hsurj (q p))
  let ρ : C(B.carrier, S.Pinched a b) := ⟨ρf, hquot.continuous_iff.2 <| by
    rw [show ρf ∘ (fun p : K => q p) = fun p : K => π p.1.1 from funext fun p => hρ p p.2]
    exact ((S.pinch a b).continuous.comp X.homeo.symm.continuous).comp
      (continuous_fst.comp continuous_subtype_val)⟩
  have h01 : ∀ x : X.surface.carrier, (x, (0 : ℝ)) ∈ K ∧ (x, (1 : ℝ)) ∈ K := fun x =>
    ⟨⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩, ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩⟩
  -- the incoming end
  have hin : ∀ y : S.surface.carrier, ρ (B.inEnd (X.homeo y)) = S.pinch a b y := fun y => by
    rw [← hbot]
    exact (hρ _ (h01 _).1).trans (congrArg (S.pinch a b) (X.homeo.symm_apply_apply y))
  -- the deformation onto the pinched surface
  obtain ⟨D, hD, hDe, hDd⟩ := exists_extendedDiscs S
  let lam : I → ℂ → ℝ := fun t z => (1 - (t : ℝ)) + t * collapseProfile z
  have hlam : Continuous fun p : I × ℂ => lam p.1 p.2 := by
    have := continuous_collapseProfile
    fun_prop
  have hda : ∀ z, D b z ∉ range (D a) := fun z =>
    disjoint_right.1 (hDd hab) (mem_range_self z)
  have hdb : ∀ z, D a z ∉ range (D b) := fun z =>
    disjoint_left.1 (hDd hab) (mem_range_self z)
  let shrink : S.index → I × ℂ → S.surface.carrier := fun i p => D i (lam p.1 p.2 • p.2)
  have hsc : ∀ i, Continuous (shrink i) := fun i =>
    (hD i).continuous.comp (hlam.smul continuous_snd)
  have hsfar : ∀ i (t : I) (z : ℂ), 3 ≤ ‖z‖ → shrink i (t, z) = D i z := fun i t z hz => by
    simp [shrink, lam, collapseProfile_of_ge hz]
  let H₁ : I × S.surface.carrier → S.surface.carrier := editPlane (hD a) (shrink a) Prod.snd
  have hH₁ : Continuous H₁ :=
    continuous_editPlane (hD a) _ _ 3 (hsc a) continuous_snd fun t z hz => hsfar a t z hz
  let H₂ : I × S.surface.carrier → S.surface.carrier := editPlane (hD b) (shrink b) H₁
  have hH₂ : Continuous H₂ := continuous_editPlane (hD b) _ _ 3 (hsc b) hH₁ fun t z hz => by
    rw [hsfar b t z hz]
    exact (editPlane_of_notMem (hD a) (shrink a) Prod.snd t (hda z)).symm
  have hH₂a : ∀ t z, H₂ (t, D a z) = shrink a (t, z) := fun t z =>
    (editPlane_of_notMem (hD b) _ _ t (hdb z)).trans (editPlane_apply (hD a) _ _ t z)
  have hH₂b : ∀ t z, H₂ (t, D b z) = shrink b (t, z) := fun t z => editPlane_apply (hD b) _ _ t z
  have hH0 : ∀ y, H₂ (0, y) = y := fun y => by
    by_cases hyb : y ∈ range (D b)
    · obtain ⟨z, rfl⟩ := hyb
      simp [hH₂b, shrink, lam]
    rw [show H₂ (0, y) = H₁ (0, y) from editPlane_of_notMem (hD b) _ _ 0 hyb]
    by_cases hya : y ∈ range (D a)
    · obtain ⟨z, rfl⟩ := hya
      rw [show H₁ (0, D a z) = shrink a (0, z) from editPlane_apply (hD a) _ _ 0 z]
      simp [shrink, lam]
    exact editPlane_of_notMem (hD a) _ _ 0 hya
  -- the height, one on the caps
  let hgt : Unit × ℂ → ℝ := fun p => max 0 (min 1 (2 - ‖p.2‖))
  have hgtc : Continuous hgt := by fun_prop
  have hgtfar : ∀ (u : Unit) (z : ℂ), 3 ≤ ‖z‖ → hgt (u, z) = 0 := fun u z hz =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  let e₁ : Unit × S.surface.carrier → ℝ := editPlane (hD a) hgt fun _ => 0
  have he₁ : Continuous e₁ :=
    continuous_editPlane (hD a) _ _ 3 hgtc continuous_const hgtfar
  let e₂ : Unit × S.surface.carrier → ℝ := editPlane (hD b) hgt e₁
  have he₂ : Continuous e₂ := continuous_editPlane (hD b) _ _ 3 hgtc he₁ fun u z hz => by
    rw [hgtfar u z hz]
    exact (editPlane_of_notMem (hD a) hgt (fun _ => (0 : ℝ)) u (hda z)).symm
  let η : S.surface.carrier → ℝ := fun y => e₂ ((), y)
  have hηb : ∀ z, η (D b z) = hgt ((), z) := fun z => editPlane_apply (hD b) _ _ () z
  have hηa : ∀ z, η (D a z) = hgt ((), z) := fun z =>
    (editPlane_of_notMem (hD b) _ _ () (hdb z)).trans (editPlane_apply (hD a) _ _ () z)
  have hηmem : ∀ y, η y ∈ Icc (0 : ℝ) 1 := fun y => by
    by_cases hyb : y ∈ range (D b)
    · obtain ⟨z, rfl⟩ := hyb
      rw [hηb]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [show η y = e₁ ((), y) from editPlane_of_notMem (hD b) _ _ () hyb]
    by_cases hya : y ∈ range (D a)
    · obtain ⟨z, rfl⟩ := hya
      rw [show e₁ ((), D a z) = hgt ((), z) from editPlane_apply (hD a) _ _ () z]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [show e₁ ((), y) = 0 from editPlane_of_notMem (hD a) _ _ () hya]
    exact ⟨le_rfl, zero_le_one⟩
  -- the deformation of the cylinder
  let place : (X.surface.carrier × ℝ) × I → X.surface.carrier × ℝ := fun p =>
    (X.homeo (H₂ (p.2, X.homeo.symm p.1.1)),
      (1 - (p.2 : ℝ)) * p.1.2 + p.2 * η (X.homeo.symm p.1.1))
  have hplace : ∀ p ∈ K, ∀ s : I, place (p, s) ∈ K := fun p hp s => by
    obtain ⟨h0, h1⟩ := hp.2
    obtain ⟨k0, k1⟩ := hηmem (X.homeo.symm p.1)
    refine ⟨mem_univ _, ?_, ?_⟩ <;> simp only [place] <;>
      nlinarith [s.2.1, s.2.2, mul_nonneg (sub_nonneg.2 s.2.2) h0, mul_nonneg s.2.1 k0,
        mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 h1), mul_nonneg s.2.1 (sub_nonneg.2 k1)]
  let P : C(K × I, B.carrier) := ⟨fun p => q (place ((p.1 : X.surface.carrier × ℝ), p.2)),
    hqc.comp_continuous (((X.homeo.continuous.comp (hH₂.comp (continuous_snd.prodMk
        (X.homeo.symm.continuous.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))))).prodMk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_subtype_val.comp continuous_snd).mul ((he₂.comp
          (continuous_const.prodMk (X.homeo.symm.continuous.comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))))))))
      ) fun p => hplace _ p.1.2 p.2⟩
  have hpair : ∀ {x x' : X.surface.carrier}, CapPair X a b x x' → ∀ s : I,
      CapPair X a b (place ((x, 1), s)).1 (place ((x', 1), s)).1 ∧
        (place ((x, 1), s)).2 = 1 ∧ (place ((x', 1), s)).2 = 1 := by
    rintro x x' ⟨z, hz, rfl, rfl⟩ s
    have hn : ‖seamReflection z‖ = ‖z‖ := by simp [seamReflection]
    have hz' : seamReflection z ∈ closedBall (0 : ℂ) 1 := by
      rwa [mem_closedBall_zero_iff, hn, ← mem_closedBall_zero_iff]
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    have hh : ∀ w : ℂ, ‖w‖ ≤ 1 → hgt ((), w) = 1 := fun w hw => by
      simp only [hgt]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hl : ∀ w : ℂ, ‖w‖ ≤ 1 → lam s w = 1 - (s : ℝ) := fun w hw => by
      simp [lam, collapseProfile_of_le (show ‖w‖ ≤ 2 by linarith)]
    have hs : (1 - (s : ℝ)) • z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
      nlinarith [norm_nonneg z, s.2.1]
    have hs' : seamReflection ((1 - (s : ℝ)) • z) ∈ closedBall (0 : ℂ) 1 := by
      simpa [seamReflection] using hs
    have ex : ∀ (i : S.index) (w : ℂ), X.homeo.symm (X.disc i w) = S.disc i w := fun i w =>
      X.homeo.symm_apply_apply _
    refine ⟨⟨_, hs, ?_, ?_⟩, ?_, ?_⟩
    · simp only [place, ex, ← hDe a hz, hH₂a, shrink, hl z hz1]
      rw [hDe a hs]
      rfl
    · simp only [place, ex, ← hDe b hz', hH₂b, shrink, hl _ (hn.trans_le hz1)]
      rw [show (1 - (s : ℝ)) • seamReflection z = seamReflection ((1 - (s : ℝ)) • z) by
        simp [seamReflection], hDe b hs']
      rfl
    · simp only [place, ex, ← hDe a hz, hηa, hh z hz1]
      ring
    · simp only [place, ex, ← hDe b hz', hηb, hh _ (hn.trans_le hz1)]
      ring
  have hwellP : ∀ p p' : K, q p = q p' → P.curry p = P.curry p' := by
    intro p p' e
    refine ContinuousMap.ext fun s => ?_
    show q (place (p.1, s)) = q (place (p'.1, s))
    rcases (hiff p p.2 p' p'.2).1 e with e | ⟨e₀, e₁', e₂'⟩
    · rw [e]
    rw [show p.1 = (p.1.1, 1) from Prod.ext rfl e₀, show p'.1 = (p'.1.1, 1) from Prod.ext rfl e₁']
    rcases e₂' with e | e <;> obtain ⟨h1, h2, h3⟩ := hpair e s
    · exact (hiff _ (hplace _ (h01 _).2 s) _ (hplace _ (h01 _).2 s)).2 (.inr ⟨h2, h3, .inl h1⟩)
    · exact (hiff _ (hplace _ (h01 _).2 s) _ (hplace _ (h01 _).2 s)).2 (.inr ⟨h3, h2, .inr h1⟩)
  let Φ : C(B.carrier, C(I, B.carrier)) := ⟨fun w => P.curry (surjInv hsurj w),
    hquot.continuous_iff.2 <| by
      rw [show (fun w => P.curry (surjInv hsurj w)) ∘ (fun p : K => q p) = P.curry from
        funext fun p => hwellP _ _ (surjInv_eq hsurj (q p))]
      exact P.curry.continuous⟩
  have hΦ : ∀ (p : K) s, Φ (q p) s = q (place (p.1, s)) := fun p s =>
    congrArg (fun f : C(I, B.carrier) => f s) (hwellP _ p (surjInv_eq hsurj (q p)))
  -- the map back
  let back : S.surface.carrier → B.carrier := fun y => q (X.homeo (H₂ (1, y)), η y)
  have hback : Continuous back := hqc.comp_continuous
    ((X.homeo.continuous.comp (hH₂.comp (continuous_const.prodMk continuous_id))).prodMk
      (he₂.comp (continuous_const.prodMk continuous_id))) fun y => ⟨mem_univ _, hηmem y⟩
  have hcap : ∀ y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1,
      back y = q (X.disc a 0, 1) := by
    have hzero : ∀ i, (∀ w, η (D i w) = hgt ((), w)) → (∀ t w, H₂ (t, D i w) = shrink i (t, w)) →
        ∀ z ∈ closedBall (0 : ℂ) 1, back (D i z) = q (X.disc i 0, 1) := by
      intro i hη' hH' z hz
      rw [mem_closedBall_zero_iff] at hz
      simp only [back, hη', hH', shrink, lam, hgt,
        collapseProfile_of_le (show ‖z‖ ≤ 2 by linarith)]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp [hDe i (mem_closedBall_self zero_le_one), SmoothModel.disc]
    rintro y (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> rw [← hDe _ hz]
    · exact hzero a hηa hH₂a z hz
    · rw [hzero b hηb hH₂b z hz]
      refine (hiff _ (h01 _).2 _ (h01 _).2).2 (.inr ⟨rfl, rfl, .inr
        ⟨0, mem_closedBall_self zero_le_one, rfl, ?_⟩⟩)
      simp [seamReflection]
  let sec : C(S.Pinched a b, B.carrier) :=
    ⟨Quot.lift back fun _ _ e => (hcap _ e.1).trans (hcap _ e.2).symm,
      continuous_quot_lift _ hback⟩
  have hsec : (sec.comp ρ).Homotopic (ContinuousMap.id _) := by
    refine ContinuousMap.Homotopic.symm ⟨{ toFun := fun p => Φ.uncurry (p.2, p.1)
                                           continuous_toFun := Φ.uncurry.continuous.comp
                                             (continuous_snd.prodMk continuous_fst)
                                           map_zero_left := ?_
                                           map_one_left := ?_ }⟩ <;> intro w <;>
      obtain ⟨⟨⟨x, t⟩, hp⟩, rfl⟩ := hsurj w
    · refine (hΦ ⟨(x, t), hp⟩ 0).trans (congrArg q ?_)
      simp [place, hH0]
    · refine (hΦ ⟨(x, t), hp⟩ 1).trans ?_
      show _ = sec (ρ (q (x, t)))
      rw [show ρ (q (x, t)) = π x from hρ _ hp]
      show q (place ((x, t), 1)) = back (X.homeo.symm x)
      simp [place, back]
  have hρsurj : Surjective (singularCohomologyB.map ℝ ℝ 1 ρ) := fun c =>
    ⟨singularCohomologyB.map ℝ ℝ 1 sec c, by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hsec, singularCohomologyB.map_id,
        LinearMap.id_apply]⟩
  exact ⟨ρ, hin, hρ, hρsurj⟩

/-- **The ends of a handle carry the Lagrangian subspaces to each other**: this holds for every
bordism with a map from the cylinder that has the identifications and the ends of a handle. -/
theorem carried_lagrangian_eq_of_quotient (G : Gluing S a b T) (X : SmoothModel S)
    {N : ClosedOrientedManifold 2} (h : T.surface.carrier ≃ₜ N.carrier)
    (B : BordismB X.surface N) (q : X.surface.carrier × ℝ → B.carrier)
    (hqc : ContinuousOn q (univ ×ˢ Icc 0 1)) (hqs : SurjOn q (univ ×ˢ Icc 0 1) univ)
    (hiff : ∀ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
      ∀ p' ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
        q p = q p' ↔ p = p' ∨
          p.2 = 1 ∧ p'.2 = 1 ∧ (CapPair X a b p.1 p'.1 ∨ CapPair X a b p'.1 p.1))
    (hbot : ∀ x, q (x, 0) = B.inEnd x)
    (hbody : ∀ x ∈ S.body, q (X.homeo x, 1) = B.outEnd (h (G.toFun x)))
    (hdisc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      q (X.disc (G.keep j) z, 1) = B.outEnd (h (T.disc j z))) :
    B.pushLagrangian X.lagrangian =
        T.lagrangian.comap
          (singularCohomologyB.map ℝ ℝ 1 (h : C(T.surface.carrier, N.carrier))) ∧
      B.pullLagrangian (T.lagrangian.comap
          (singularCohomologyB.map ℝ ℝ 1 (h : C(T.surface.carrier, N.carrier)))) =
            X.lagrangian := by
  obtain ⟨ρ, hin, hρ, hρsurj⟩ := exists_pinchMap G.ne X B q hqc hqs hiff hbot
  have hout : ∀ y, ρ (B.outEnd (h y)) = G.collapse y := by
    intro y
    by_cases hy : y ∈ T.body
    · obtain ⟨x, hx, rfl⟩ := G.image_body.symm ▸ hy
      rw [← hbody x hx, G.collapse_toFun x hx]
      exact (hρ _ ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩).trans
        (congrArg (S.pinch a b) (X.homeo.symm_apply_apply x))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 hy)
      obtain ⟨z, hz, rfl⟩ := hj
      have hz' := ball_subset_closedBall hz
      rw [← hdisc j z hz', G.collapse_disc j z hz']
      exact (hρ _ ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩).trans
        (congrArg (S.pinch a b) (X.homeo.symm_apply_apply _))
  have hin' : ρ.comp (B.inEnd.comp (X.homeo : C(S.surface.carrier, X.surface.carrier))) =
      S.pinch a b := ContinuousMap.ext hin
  have hout' : ρ.comp (B.outEnd.comp (h : C(T.surface.carrier, N.carrier))) = G.collapse :=
    ContinuousMap.ext hout
  obtain ⟨hpush, hpull⟩ := Gluing.carried_lagrangian_eq G ρ
    (B.inEnd.comp (X.homeo : C(S.surface.carrier, X.surface.carrier)))
    (B.outEnd.comp (h : C(T.surface.carrier, N.carrier)))
    (by rw [hin']) (by rw [hout']) hρsurj
  have hinj : ∀ {M' : Type} [TopologicalSpace M'] {M'' : Type} [TopologicalSpace M'']
      (e : M' ≃ₜ M''), Injective (singularCohomologyB.map ℝ ℝ 1 (e : C(M', M''))) := by
    intro M' _ M'' _ e u v huv
    have hid : ∀ c, singularCohomologyB.map ℝ ℝ 1 (e.symm : C(M'', M'))
        (singularCohomologyB.map ℝ ℝ 1 (e : C(M', M'')) c) = c := fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (e : C(M', M'')).comp (e.symm : C(M'', M')) = ContinuousMap.id _ from
          ContinuousMap.ext e.apply_symm_apply, singularCohomologyB.map_id, LinearMap.id_apply]
    rw [← hid u, huv, hid]
  simp only [singularCohomologyB.map_comp, Submodule.comap_comp, Submodule.map_comp] at hpush hpull
  constructor
  · rw [pushLagrangian, ← hpush, Submodule.comap_map_eq_of_injective (hinj h)]
    rfl
  · show (Submodule.comap _ (Submodule.comap _ T.lagrangian)).map _ = Submodule.comap _ S.lagrangian
    rw [← hpull, Submodule.comap_map_eq_of_injective (hinj X.homeo)]

namespace IsHandleMap

variable {G : Gluing S a b T} {X : SmoothModel S} {Y : SmoothModel T}
  {B : BordismB X.surface Y.surface} {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}

/-- A handle map's bordism carries the Lagrangian subspace of either model to that of the
other. -/
theorem carried_lagrangian_eq (hq : IsHandleMap G X Y B q r) :
    B.pushLagrangian X.lagrangian = Y.lagrangian ∧ B.pullLagrangian Y.lagrangian = X.lagrangian :=
  carried_lagrangian_eq_of_quotient G X Y.homeo B q hq.continuousOn hq.surjOn hq.eq_iff hq.bottom
    hq.top_body hq.top_disc

end IsHandleMap

/-- **A handle cobordism carries the Lagrangian subspaces.** -/
theorem IsHandle.carriesLagrangians {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {G : Gluing S a b T} {X : SmoothModel S} {Y : SmoothModel T}
    {lS : S.index → C} {l : T.index → C} {V V' : C}
    {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)} (hW : IsHandle G X Y E W) :
    CarriesLagrangians W := by
  obtain ⟨-, -, -, -, q, hq, -⟩ := hW
  exact hq.carried_lagrangian_eq

end BordismPresentation.ModularFunctor

end
