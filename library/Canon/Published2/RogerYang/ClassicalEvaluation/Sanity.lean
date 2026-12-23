/-
Tests for the values of the map of Roger and Yang.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.PunctureTripleValue
import Canon.Lemmas.FurtherTheory.RogerYang.SignedCharacter
import Canon.Lemmas.Links2.Teichmuller.ArcLifts
import Canon.Lemmas.Skein.RogerYang.Classical.Assembly
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Lemmas.Skein.RogerYang.Poisson.ArcDeterminantsTransfer
import Canon.Published2.RogerYang.ClassicalEvaluation
import Canon.Published2.RogerYang.FramedArc
import Canon.Published2.RogerYang.LambdaLength
import Canon.Skein.RogerYang.Sanity

/-!
# Tests for the values of the map of Roger and Yang

At every point of the decorated Teichmüller space of a punctured surface the map of Roger and Yang
has a value, and the value of every framed arc, with crossings or without, is its lambda length up
to sign.  Together these values form the map.  They satisfy the puncture relation with the lengths
of the horocycles.

A simple arc goes to `exp (δ / 2)`, a simple essential loop to `2 cosh (ℓ / 2)`, a trivial loop to
`-2`, a loop around a puncture to `2` and a crossing to the sum of its smoothings.  There is only
one evaluation at a point, and one map, where the curves without crossings span.  A homomorphism
that is right on punctures and closed curves but changes the sign of an arc is no evaluation, and
the evaluation at one point, as constant functions, is not the map.
-/

namespace Published2.RogerYang.ClassicalEvaluationSanity

open Filter Set Skein.RogerYang Teichmuller Topology
open scoped Manifold ContDiff MatrixGroups

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {ι : S → Sbar} {g n : ℕ}

/-- At every point of decorated Teichmüller space there is an evaluation.  The absolute value of
every framed arc is its lambda length. -/
theorem exists_isClassicalEvaluation (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (x : DecoratedSpace ι) {R : Type*}
    [CommRing R] (u : ((range ι)ᶜ : Set Sbar) → Rˣ) (ev : R →+* ℂ)
    (hev : ∀ v, ev (u v) = (x.horocycleLength ⟨v.1, v.2⟩ : ℝ)) :
    ∃ φ : ClassicalLimit o R u →+* ℂ, IsClassicalEvaluation x ev φ ∧
      ∀ (L : Link (range ι)ᶜ) (a : ℝ × ℝ → Sbar × ℝ) (r : ℝ), IsFramedArc (range ι)ᶜ a →
        L.1 = a '' Skein.bandRect → HasLambdaLength x (fun t => (a (t, 0)).1) r →
        ‖φ (ClassicalLimit.mk o R u L)‖ = r := by
  obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, p, hp, hx, harc⟩ :=
    Classical.exists_linkValue o hS hn x
  let := ev.toAlgebra
  have hsmul : ∀ (r : R) (z : ℂ), r • z = ev r * z := fun r z => rfl
  obtain ⟨Φ, hΦ, hW⟩ := exists_addMonoidHom_of_linkValue o (u := u) (s := 1) ev (map_one ev) W h₁ h₂
    (fun v Lp Ll Lr h => by rw [hev, h₃ v Lp Ll Lr h]) h₄ h₅
  obtain ⟨φ, hφ⟩ := ClassicalLimit.exists_algHom o R u { Φ with map_smul' := hΦ }
    (fun α β => by
      change Φ _ = Φ _ * Φ _
      rw [hW, hW, hW, h₆]) (by
      change Φ _ = 1
      rw [hW, h₇])
  have hval : ∀ L, φ (ClassicalLimit.mk o R u L) = W L := fun L => (hφ L).trans (hW L)
  refine ⟨φ, ⟨φ.commutes, hev, fun L n m c a h => (hval L).trans (h₈ L n m c a h)⟩, ?_⟩
  rintro L a r ha hL ⟨p', hp', l, q₀, q₁, g₀, g₁, hx', hl, hk, hg₀, hg₁, hl₀, hl₁, rfl⟩
  have hW' := Poisson.HasArcDeterminants.of_exists hS (W := W) ⟨p, hp, hx,
    fun L β hβ hL σ l q q' a b h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      harc L β hβ hL σ h1 h2 h3 h4 l h5 q q' a b h6 h7 h8 h9⟩
  have hσ : ∀ t : ℝ, Real.sigmoid t ∈ Ioo (0 : ℝ) 1 := fun t =>
    ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  have hσ₀ : Tendsto Real.sigmoid atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atBot, Eventually.of_forall fun t => (hσ t).1⟩
  have hσ₁ : Tendsto Real.sigmoid atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atTop, Eventually.of_forall fun t => (hσ t).2⟩
  have hdet : ∀ (g g' : SL(2, ℝ)) (h h' : ℝ),
      Matrix.det (Matrix.of ![Penner.cuspVector g h, Penner.cuspVector g' h']) =
        vecDet (Classical.cuspVec g h) (Classical.cuspVec g' h') := fun g g' h h' => by
    rw [ArcLifts.det_cuspVector, Classical.vecDet_cuspVec]
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply]
    ring
  rw [hdet]
  exact (congrArg norm (hval L)).trans <| hW' L a ha
    (hL.trans (by simp [Skein.bandSystemSet, Skein.bandSet, Skein.arcBandSet, iUnion_const]))
    p' hp' hx' _ continuous_sigmoid hσ hσ₀ hσ₁
    ⟨_, hl.comp_continuous continuous_sigmoid hσ⟩ (fun t => hk _ (hσ t)) q₀ q₁ g₀ g₁ hg₀ hg₁
    (hl₀.comp hσ₀) (hl₁.comp hσ₁)

/-- The map of Roger and Yang exists: the map to the functions on decorated Teichmüller space.  It
sends a framed arc to its lambda length, up to sign. -/
theorem exists_isClassicalMap (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) {R : Type*} [CommRing R]
    (u : ((range ι)ᶜ : Set Sbar) → Rˣ) (ev : R →+* (DecoratedSpace ι → ℂ))
    (hev : ∀ v x, ev (u v) x = (x.horocycleLength ⟨v.1, v.2⟩ : ℝ)) :
    ∃ Φ : ClassicalLimit o R u →+* (DecoratedSpace ι → ℂ), IsClassicalMap ev Φ ∧
      ∀ (L : Link (range ι)ᶜ) (a : ℝ × ℝ → Sbar × ℝ) (r : DecoratedSpace ι → ℝ),
        IsFramedArc (range ι)ᶜ a → L.1 = a '' Skein.bandRect →
        (∀ x, HasLambdaLength x (fun t => (a (t, 0)).1) (r x)) →
        ∀ x, ‖Φ (ClassicalLimit.mk o R u L) x‖ = r x := by
  choose φ hφ hr using fun x => exists_isClassicalEvaluation o hS hn x u
    ((Pi.evalRingHom _ x).comp ev) fun v => hev v x
  exact ⟨RingHom.pi φ, hφ, fun L a r ha hL h x => hr x L a (r x) ha hL (h x)⟩

section Relations

variable {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]
  {u : ((range ι)ᶜ : Set Sbar) → Rˣ} {ev : R →+* ℂ} {φ : ClassicalLimit o R u →+* ℂ}

/-- The puncture relation at a point: the value of a curve with two ends at a puncture, times the
length of the horocycle there, is the sum of the values of the two curves in which these ends are
joined to the left and to the right of the puncture. -/
theorem horocycleLength_mul {x : DecoratedSpace ι} (h : IsClassicalEvaluation x ev φ)
    (v : ((range ι)ᶜ : Set Sbar)) {Lp Ll Lr : Link (range ι)ᶜ}
    (hL : IsPunctureTriple o v.1 Lp Ll Lr) :
    (x.horocycleLength ⟨v.1, v.2⟩ : ℝ) * φ (ClassicalLimit.mk o R u Lp) =
      φ (ClassicalLimit.mk o R u Ll) + φ (ClassicalLimit.mk o R u Lr) := by
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R 1 u))).2
    (Submodule.subset_span (.inl (.inl (.inr ⟨v, Lp, Ll, Lr, hL, rfl⟩))))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero, inv_one,
    Units.val_one, one_smul, one_smul] at h0
  have h1 : (u v : R) • ClassicalLimit.mk o R u Lp =
      ClassicalLimit.mk o R u Ll + ClassicalLimit.mk o R u Lr := e.injective <| by
    rw [map_smul, map_add, he, he, he]
    exact h0
  have h2 := congrArg φ h1
  rw [Algebra.smul_def, map_mul, map_add, h.1, h.2.1] at h2
  exact h2

/-- An evaluation determines the lengths of the horocycles at its point. -/
theorem horocycleLength_eq {x y : DecoratedSpace ι} (hx : IsClassicalEvaluation x ev φ)
    (hy : IsClassicalEvaluation y ev φ) : x.horocycleLength = y.horocycleLength :=
  funext fun v => Subtype.ext <| by exact_mod_cast (hx.2.1 v).symm.trans (hy.2.1 v)

end Relations

/-! ### Values and uniqueness -/

section Values

variable {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]
  {u : ((range ι)ᶜ : Set Sbar) → Rˣ} {ev : R →+* ℂ} {φ φ' : ClassicalLimit o R u →+* ℂ}
  {x : DecoratedSpace ι}

/-- The value of a simple ideal arc is its lambda length `exp (δ / 2)`. -/
theorem map_arc (h : IsClassicalEvaluation x ev φ) {L : Link (range ι)ᶜ} {a : ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a) {A : Set S}
    (hA : ι ⁻¹' ((fun t => (a (t, 0)).1) '' Ioo 0 1) = A) (ha : IsIdealArc ι A) :
    φ (ClassicalLimit.mk o R u L) = (Real.exp (x.signedLength A / 2) : ℝ) := by
  rw [h.2.2 L 0 1 _ _ hL, classicalValue, Fin.prod_univ_zero, one_mul, Fin.prod_univ_one, arcValue,
    hA, if_pos ha]

/-- The value of a simple loop that bounds no disc free of punctures is `2 cosh (ℓ / 2)`. -/
theorem map_loop (h : IsClassicalEvaluation x ev φ) (hι : Function.Injective ι)
    {L : Link (range ι)ᶜ} {c : ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless (fun _ : Fin 1 => c) fun j : Fin 0 => j.elim0) {γ : C(Circle, S)}
    (hγ : ∀ s, ι (γ (Circle.exp (2 * Real.pi * s))) = (c (s, 0)).1)
    (hd : ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (c (s, 0)).1) ∧
        d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι) :
    φ (ClassicalLimit.mk o R u L) =
      (2 * Real.cosh (FiniteAreaSpace.lengthFunction γ x.forget / 2) : ℝ) := by
  have hex : ∃ γ : C(Circle, S), ∀ s, ι (γ (Circle.exp (2 * Real.pi * s))) = (c (s, 0)).1 := ⟨γ, hγ⟩
  have he : hex.choose = γ := ContinuousMap.ext fun z => by
    have hz : Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) = z := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    rw [← hz]
    exact hι ((hex.choose_spec _).trans (hγ _).symm)
  rw [h.2.2 L 1 0 _ _ hL, classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one, loopValue,
    if_neg hd, dif_pos hex, he]

/-- The value of a link with a crossing is the sum of the values of its two smoothings.  A trivial
loop multiplies the value by `-2`, and a loop around a puncture by `2`. -/
theorem map_relations (h : IsClassicalEvaluation x ev φ) {L L₁ L₂ : Link (range ι)ᶜ} :
    (IsCrossingTriple o L L₁ L₂ → φ (ClassicalLimit.mk o R u L) =
      φ (ClassicalLimit.mk o R u L₁) + φ (ClassicalLimit.mk o R u L₂)) ∧
    (IsTrivialLoopUnion o L L₁ →
      φ (ClassicalLimit.mk o R u L₁) = -2 * φ (ClassicalLimit.mk o R u L)) ∧
    ∀ v : ((range ι)ᶜ : Set Sbar), IsPunctureLoopUnion o v.1 L L₁ →
      φ (ClassicalLimit.mk o R u L₁) = 2 * φ (ClassicalLimit.mk o R u L) := by
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  refine ⟨fun hL => ?_, fun hL => ?_, fun v hL => ?_⟩
  · rw [← map_add]
    exact congrArg φ (e.injective (by simpa [he] using ModuleSanity.mk_crossing o R 1 u hL))
  · have h1 : ClassicalLimit.mk o R u L₁ = (-2 : R) • ClassicalLimit.mk o R u L :=
      e.injective (by simpa [he, one_add_one_eq_two] using ModuleSanity.mk_trivialLoop o R 1 u hL)
    rw [h1, Algebra.smul_def, map_mul, h.1, map_neg, map_ofNat]
  · have h1 : ClassicalLimit.mk o R u L₁ = (2 : R) • ClassicalLimit.mk o R u L :=
      e.injective (by
        simpa [he, one_add_one_eq_two] using ModuleSanity.mk_punctureLoop o R 1 u v hL)
    rw [h1, Algebra.smul_def, map_mul, h.1, map_ofNat]

section Span

-- The curves without crossings span the classical limit.  This is proved with the statements, for
-- every punctured surface.
variable (hspan : Submodule.span R {b | ∃ (L : Link (range ι)ᶜ) (n m : ℕ)
  (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ),
    L.IsCrossingless c a ∧ ClassicalLimit.mk o R u L = b} = ⊤)

include hspan

/-- **Uniqueness.**  Where the curves without crossings span, there is only one evaluation at a
point. -/
theorem eq_of_span (h : IsClassicalEvaluation x ev φ) (h' : IsClassicalEvaluation x ev φ') :
    φ = φ' := by
  refine RingHom.ext fun b => ?_
  induction (hspan ▸ Submodule.mem_top : b ∈ Submodule.span R _) using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨L, n, m, c, a, hL, rfl⟩ := hb
    rw [h.2.2 L n m c a hL, h'.2.2 L n m c a hL]
  | zero => rw [map_zero, map_zero]
  | add b b' _ _ hb hb' => rw [map_add, map_add, hb, hb']
  | smul r b _ hb => rw [Algebra.smul_def, map_mul, map_mul, hb, h.1, h'.1]

/-- There is only one map with given values of the coefficients. -/
theorem map_eq_of_span {ev : R →+* (DecoratedSpace ι → ℂ)}
    {Φ Φ' : ClassicalLimit o R u →+* (DecoratedSpace ι → ℂ)} (h : IsClassicalMap ev Φ)
    (h' : IsClassicalMap ev Φ') : Φ = Φ' :=
  RingHom.ext fun b => funext fun x => DFunLike.congr_fun (eq_of_span hspan (h x) (h' x)) b

/-- **Arcs with crossings.**  Every evaluation sends every framed arc to its lambda length, up to
sign. -/
theorem norm_map_framedArc (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (h : IsClassicalEvaluation x ev φ) {L : Link (range ι)ᶜ} {a : ℝ × ℝ → Sbar × ℝ} {r : ℝ}
    (ha : IsFramedArc (range ι)ᶜ a) (hL : L.1 = a '' Skein.bandRect)
    (hr : HasLambdaLength x (fun t => (a (t, 0)).1) r) :
    ‖φ (ClassicalLimit.mk o R u L)‖ = r := by
  obtain ⟨φ', h', hφ'⟩ := exists_isClassicalEvaluation o hS hn x u ev h.2.1
  rw [eq_of_span hspan h h']
  exact hφ' L a r ha hL hr

end Span

end Values

/-- **The coefficients of the source.**  Over the complex Laurent polynomials in the punctures there
is a map of Roger and Yang that is linear over the complex numbers. -/
theorem exists_isClassicalMap_laurent (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (u : ((range ι)ᶜ : Set Sbar) → (AddMonoidAlgebra ℂ (((range ι)ᶜ : Set Sbar) →₀ ℤ))ˣ)
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) :
    ∃ (ev : AddMonoidAlgebra ℂ (((range ι)ᶜ : Set Sbar) →₀ ℤ) →+* (DecoratedSpace ι → ℂ))
      (Φ : ClassicalLimit o _ u →+* (DecoratedSpace ι → ℂ)),
      (∀ (z : ℂ) x, ev (AddMonoidAlgebra.single 0 z) x = z) ∧ IsClassicalMap ev Φ := by
  obtain ⟨ev, hz, hv⟩ := exists_ringHom_horocycle ι (RingHom.id ℂ)
  obtain ⟨Φ, hΦ, -⟩ := exists_isClassicalMap o hS hn u ev fun v x => by rw [hu, hv]
  exact ⟨ev, Φ, hz, hΦ⟩

/-! ### Homomorphisms that are no evaluations -/

/-- **Arcs count.**  On a sphere with four punctures there is a homomorphism that has the right
values on the coefficients, the punctures and the closed curves without crossings, and changes the
sign of an arc.  It is no evaluation. -/
theorem exists_not_isClassicalEvaluation :
    ∃ (U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (x : DecoratedSpace (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (u : ((range (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) → ℂˣ)
      (φ : ClassicalLimit (Manifold.sphereOrientation 2) ℂ u →+* ℂ),
      (∀ z, φ (algebraMap ℂ _ z) = z) ∧ (∀ v, (u v : ℂ) = (x.horocycleLength ⟨v.1, v.2⟩ : ℝ)) ∧
      (∀ (L : Link _) (n : ℕ) (c : Fin n → ℝ × ℝ → _) (a : Fin 0 → ℝ × ℝ → _),
        L.IsCrossingless c a → φ (ClassicalLimit.mk _ ℂ u L) = classicalValue x c a) ∧
      ¬ IsClassicalEvaluation x (RingHom.id ℂ) φ := by
  obtain ⟨U, k, α, hU, hk, hα⟩ := FurtherTheory.RogerYang.exists_sphere_arc
  obtain ⟨-, F, E, T, -⟩ := hU.isLocallyPlanar_sphere le_rfl
  obtain ⟨y, -⟩ := exists_point_lambdaLength hU T (y := fun _ => 1) fun _ => one_pos
  let x : DecoratedSpace (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨y.forget, fun _ => ⟨1, one_pos⟩⟩
  have hv : k 0 ∈ (range (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ :=
    (hα.1.2.2.2.2.2.1 0 (0, 0) (by norm_num [Skein.bandRect])).2 (.inl rfl)
  obtain ⟨φ, hφ, hval⟩ := FurtherTheory.RogerYang.exists_signedCharacter
    (Manifold.sphereOrientation 2) hU (by norm_num) x (fun _ => (1 : ℂˣ)) (RingHom.id ℂ)
    (fun v => by simp [x]) ⟨k 0, hv⟩
  refine ⟨U, x, _, φ, hφ, fun v => by simp [x], fun L n c a h => ?_, fun h => ?_⟩
  · rw [hval L n 0 c a h, Quantum.endsIn_eq h.1 h.2.1 (singleton_subset_iff.2 hv)]
    simp
  · have h1 : Quantum.endsIn α {k 0} = 1 := by
      rw [Quantum.endsIn_eq hα.1 hα.2.1 (singleton_subset_iff.2 hv), Nat.card_eq_one_iff_exists]
      refine ⟨⟨(0, false), by
        simp [Straighten.endPoint, Poisson.heightBand, Straighten.endFlip]⟩, ?_⟩
      rintro ⟨⟨i, b⟩, hb⟩
      cases b
      · exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
      · simp [Straighten.endPoint, Poisson.heightBand, Straighten.endFlip] at hb
        exact absurd hb hk.symm
    have h2 := hval α _ _ _ _ hα
    rw [h.2.2 α _ _ _ _ hα, h1, pow_one, neg_one_mul, self_eq_neg, classicalValue,
      Fin.prod_univ_zero, one_mul, Fin.prod_univ_one, arcValue,
      if_pos (Span.isIdealArc_of_ne hU.2.1.isEmbedding hα 0 hk)] at h2
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne' h2

/-- **The values vary.**  On a sphere with four punctures the evaluation at one point, as constant
functions, is not the map of Roger and Yang. -/
theorem exists_not_isClassicalMap :
    ∃ (U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (x : DecoratedSpace (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (u : ((range (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) → ℂˣ)
      (φ : ClassicalLimit (Manifold.sphereOrientation 2) ℂ u →+* ℂ),
      IsClassicalEvaluation x (RingHom.id ℂ) φ ∧
        ¬ IsClassicalMap (Pi.constRingHom _ ℂ) ((Pi.constRingHom _ ℂ).comp φ) := by
  obtain ⟨U, k, α, hU, hk, hα⟩ := FurtherTheory.RogerYang.exists_sphere_arc
  obtain ⟨-, F, E, T, -⟩ := hU.isLocallyPlanar_sphere le_rfl
  obtain ⟨y, -⟩ := exists_point_lambdaLength hU T (y := fun _ => 1) fun _ => one_pos
  obtain ⟨v, hv⟩ := nonempty_of_ncard_ne_zero (hU.2.2.2.trans_ne (by norm_num))
  obtain ⟨φ, hφ, -⟩ := exists_isClassicalEvaluation (Manifold.sphereOrientation 2) hU (by norm_num)
    ⟨y.forget, fun _ => ⟨1, one_pos⟩⟩ (fun _ => (1 : ℂˣ)) (RingHom.id ℂ) fun v => by simp
  refine ⟨U, _, _, φ, hφ, fun h => ?_⟩
  have h2 := (h ⟨y.forget, fun _ => ⟨2, two_pos⟩⟩).2.1 ⟨v, hv⟩
  norm_num at h2

end Published2.RogerYang.ClassicalEvaluationSanity
