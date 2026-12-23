import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModifiedTwice
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ModifiedSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.TypicalStrand

/-!
# Values along a sphere crossed by a projective strand

A triple cut along a sphere that separates and is crossed by a bundle with a projective strand:
where the bundle maps to the unit by zero only its invariant vanishes, and where it maps by the
multiples of one morphism the invariants of two sums with one second piece are as those of the
first pieces that show this morphism. The pieces are assumed to have projective strands leaving
the balls, which modifications turn into pieces with classes of non-integral values.

## Main results

* `Canon.ColouredTriple.IsSphereSum.value_eq_zero_of_projective`
* `Canon.ColouredTriple.IsSphereSum.value_cut_of_projective`
-/

noncomputable section

open CategoryTheory Set Function Metric
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

private lemma half_ne_intCast (n : ℤ) : (1 / 2 : ℂ) ≠ n := fun hn => by
  have h2 : (2 : ℤ) * n = 1 := by
    have : (2 : ℂ) * n = 1 := by rw [← hn]; norm_num
    exact_mod_cast this
  omega

private lemma image_box_subset {M : Type*} (φ : E3 → M) :
    (φ ∘ ballBox) '' closedBox ⊆ φ '' closedBall 0 4 := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, ball_subset_closedBall (ballBox_mem_ball (hz 0)
    ⟨by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩ (hz 2)), rfl⟩

/-- An order with an extended invariant is not divisible by four. -/
theorem IsExtendedCGPInvariant.not_four_dvd {X : ColouredTriple r} {v : ℂ}
    (hv : X.IsExtendedCGPInvariant v) : ¬ 4 ∣ r :=
  hv.2.2.elim (fun h => h.2.1) fun ⟨_, _, _, _, h⟩ => h.2.1

/-- The extended value is one of a computable presentation where the class is no integral one. -/
theorem IsExtendedCGPInvariant.isCGPInvariant {X : ColouredTriple r} {v : ℂ}
    (hv : X.IsExtendedCGPInvariant v)
    (hω : ∃ γ : C(Circle, ↥X.graph.imageᶜ),
      ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) :
    X.IsCGPInvariant v := by
  have hr := hv.not_four_dvd
  obtain ⟨y, hy⟩ := exists_isCGPInvariant hr X hv.1 hv.2.1.1 hω
  obtain ⟨z, -, hz⟩ := existsUnique_isExtendedCGPInvariant hr X hv.1 hv.2.1
  rwa [(hz v hv).trans (hz y ⟨hv.1, hv.2.1, .inl hy⟩).symm]

namespace IsSphereSum

variable {X Y₁ Y₂ : ColouredTriple r} {φ₁ : E3 → Y₁.manifold.carrier}
  {φ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
  {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- An end across the sphere is coloured as a strand of the sum and of both pieces. -/
theorem exists_strand (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    {q : TangleEnd (UnrolledWeightModule r)} (hq : q ∈ t) :
    (∃ e, X.graph.strandColour e = q.1) ∧ (∃ e, Y₁.graph.strandColour e = q.1) ∧
      ∃ e, Y₂.graph.strandColour e = q.1 := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hq
  obtain ⟨P, hP, hPY⟩ := h.row
  obtain ⟨d, hd, hcol⟩ := hP.exists_colour j
  obtain ⟨hdY, hmem⟩ := (congrArg RibbonPicture.ribbons hPY).superset
    (show _ ∈ (P.map φ₁).ribbons from ⟨d, hd, rfl⟩)
  obtain ⟨v, hv, hvd⟩ := hmem
  obtain ⟨hdX, -⟩ := (congrArg RibbonPicture.ribbons h.exterior₁.picture).subset
    ⟨_, ⟨hdY, show φ₁ d.framed.proj ∉ φ₁ '' closedBall 0 1 from by
      rw [show φ₁ d.framed.proj = φ₁ v from hvd.symm]; exact h.collar₁ hv⟩, rfl⟩
  obtain ⟨d', ⟨hd'Y, -⟩, hd'⟩ := (congrArg RibbonPicture.ribbons h.exterior₂.picture).superset
    ⟨hdX, φ₂ (sphereTurn v), h.collar₂ (sphereTurn_mem_collarShell hv),
      (h.turn v hv).symm.trans (congrArg e₁ hvd)⟩
  have hc' : d'.colour = d.colour :=
    (congrArg RibbonPoint.colour hd' :)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, s, -, a, -, he⟩ := hdX
    exact ⟨e, ((congrArg RibbonPoint.colour he).symm :).trans hcol⟩
  · obtain ⟨e, s, -, a, -, he⟩ := hdY
    exact ⟨e, ((congrArg RibbonPoint.colour he).symm :).trans hcol⟩
  · obtain ⟨e, s, -, a, -, he⟩ := hd'Y
    exact ⟨e, ((congrArg RibbonPoint.colour he).symm :).trans (hc'.trans hcol)⟩

/-- If the bundle across the sphere maps to the unit by zero only, a computable value of the sum
is zero. -/
theorem eq_zero_of_isCGPInvariant (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (hc₁ : ConnectedSpace Y₁.manifold.carrier) (hc₂ : ConnectedSpace Y₂.manifold.carrier)
    (hY₁ : Y₁.IsCompatible) (hY₂ : Y₂.IsCompatible) (hP : ∃ e ∈ t, Projective e.1)
    (hω₁ : ∃ γ : C(Circle, ↥Y₁.graph.imageᶜ),
      ∀ m : ℤ, Y₁.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    (hω₂ : ∃ γ : C(Circle, ↥Y₂.graph.imageᶜ),
      ∀ m : ℤ, Y₂.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    (h0 : ∀ c : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      c = 0)
    {v : ℂ} (hv : X.IsCGPInvariant v) : v = 0 := by
  obtain ⟨y₁, hy₁⟩ := exists_isCGPInvariant hv.2.1 Y₁ hc₁ hY₁ hω₁
  obtain ⟨c, hc⟩ := exists_sum_content Y₂ hc₂ hY₂ hω₂ φ₂ hP
  exact (hc X Y₁ φ₁ e₁ e₂ x h hc₁ hω₁ v y₁ hv hy₁).1 (h0 c)

variable {X' Y₁' : ColouredTriple r} {φ₁' : E3 → Y₁'.manifold.carrier}
  {e₁' : Y₁'.manifold.carrier → X'.manifold.carrier}
  {e₂' : Y₂.manifold.carrier → X'.manifold.carrier} {x' : Fin t.length → ℝ}
  {f : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r)))}
  {P P' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {d d' : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t []}
  {v v₁ v' v₁' : ℂ}

/-- The computable values of two sums with one second piece whose first pieces show drawings that
evaluate to `f`, the bundle mapping to the unit by the multiples of `f` only, are as those of the
first pieces. -/
theorem mul_eq_mul_of_isCGPInvariant (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (h' : X'.IsSphereSum Y₁' Y₂ φ₁' φ₂ e₁' e₂' t x')
    (hc₁ : ConnectedSpace Y₁.manifold.carrier) (hc₁' : ConnectedSpace Y₁'.manifold.carrier)
    (hc₂ : ConnectedSpace Y₂.manifold.carrier) (hY₂ : Y₂.IsCompatible)
    (hP' : ∃ e ∈ t, Projective e.1)
    (hω₁ : ∃ γ : C(Circle, ↥Y₁.graph.imageᶜ),
      ∀ m : ℤ, Y₁.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    (hω₁' : ∃ γ : C(Circle, ↥Y₁'.graph.imageᶜ),
      ∀ m : ℤ, Y₁'.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    (hω₂ : ∃ γ : C(Circle, ↥Y₂.graph.imageᶜ),
      ∀ m : ℤ, Y₂.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    (hf : ∀ c : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      ∃ z : ℂ, c = z • f)
    (hd : IsDrawing P d) (hshow : (RibbonPicture.ofGraph Y₁.graph).restrict
      ((φ₁ ∘ ballBox) '' closedBox) = P.map (φ₁ ∘ ballBox))
    (hdf : d.eval id (fun _ _ g => g) = f)
    (hd' : IsDrawing P' d') (hshow' : (RibbonPicture.ofGraph Y₁'.graph).restrict
      ((φ₁' ∘ ballBox) '' closedBox) = P'.map (φ₁' ∘ ballBox))
    (hdf' : d'.eval id (fun _ _ g => g) = f)
    (hv : X.IsCGPInvariant v) (hv₁ : Y₁.IsCGPInvariant v₁)
    (hv' : X'.IsCGPInvariant v') (hv₁' : Y₁'.IsCGPInvariant v₁') :
    v * v₁' = v' * v₁ := by
  obtain ⟨c, hc⟩ := exists_sum_content Y₂ hc₂ hY₂ hω₂ φ₂ hP'
  obtain ⟨z, hz⟩ := hf c
  rw [(hc X Y₁ φ₁ e₁ e₂ x h hc₁ hω₁ v v₁ hv hv₁).2 P d z hd hshow (hdf.symm ▸ hz.symm),
    (hc X' Y₁' φ₁' e₁' e₂' x' h' hc₁' hω₁' v' v₁' hv' hv₁').2 P' d' z hd' hshow'
      (hdf'.symm ▸ hz.symm)]
  ring

omit f in
/-- A sum whose second piece is modified off its ball, with a modification of the first piece
added, is one of triples that have the values of the given ones and non-integral classes. -/
private theorem exists_modified (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (hX : X.IsCompatible) (hY₁ : Y₁.IsCompatible)
    (hp₁ : ∃ e, Projective (Y₁.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₁.graph.domain e), Y₁.graph.curve e s ∉ φ₁ '' closedBall 0 4)
    {Q W : UnrolledWeightModule r} {α : ℂ}
    {f₂ : CouponColour (UnrolledWeightModule r) [(Q, true)]
      [(highestWeightModule r α, true), (W, true)]}
    {g₂ : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
      [(Q, true)]}
    {χ : E3 → Y₂.manifold.carrier} (hχ : Y₂.IsModificationBox Q χ)
    (hd : Disjoint (φ₂ '' closedBall 0 4) (range χ)) (hα : ∀ n : ℤ, α ≠ n) (hfg : f₂ ≫ g₂ = 𝟙 _)
    (hW : ∀ d, weightDegree d Q → weightDegree (d - QuotientAddGroup.mk (α + r - 1)) W)
    {G₂ : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) Y₂.manifold.carrier} (hG₂ : G₂.numEnds = 0)
    {θ₂ : singularHomology 1 ↥G₂.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hm₂ : Y₂.IsModificationWith χ f₂ g₂ G₂ θ₂) :
    ∃ (G₁ : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) Y₁.manifold.carrier) (hG₁ : G₁.numEnds = 0)
      (θ₁ : singularHomology 1 ↥G₁.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hG : G.numEnds = 0)
      (θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsSphereSum ⟨X.manifold, G, hG, θ⟩ ⟨Y₁.manifold, G₁, hG₁, θ₁⟩ ⟨Y₂.manifold, G₂, hG₂, θ₂⟩
          φ₁ φ₂ e₁ e₂ t x ∧
        IsCompatible ⟨Y₁.manifold, G₁, hG₁, θ₁⟩ ∧
        (∃ γ : C(Circle, ↥G₁.imageᶜ),
          ∀ m : ℤ, θ₁ (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) ∧
        (∀ U ⊆ φ₁ '' closedBall 0 4,
          (RibbonPicture.ofGraph G₁).restrict U = (RibbonPicture.ofGraph Y₁.graph).restrict U) ∧
        (∀ v, X.IsExtendedCGPInvariant v → IsCGPInvariant ⟨X.manifold, G, hG, θ⟩ v) ∧
        ∀ v, Y₁.IsExtendedCGPInvariant v → IsCGPInvariant ⟨Y₁.manifold, G₁, hG₁, θ₁⟩ v := by
  obtain ⟨Q₁, χ₁, hχ₁, hd₁⟩ := exists_isModificationBox_off (h.chart₁.isClosed_image 4) hp₁
  have := hχ₁.projective
  obtain ⟨W₁, f₁, g₁, hfg₁, hW₁⟩ := exists_modificationCoupons α Q₁
  obtain ⟨G₁, hG₁, θ₁, G, hG, θ, hm₁, hm, hs⟩ :=
    h.exists_modification₁ hX hY₁ hχ₁ hd₁ hα hfg₁ hW₁
  obtain ⟨_, hcomp⟩ := id hm.isCompatible
  obtain ⟨G', hG', θ', hm', hs'⟩ := hs.exists_modification₂ hcomp hχ hd hα hfg hW hG₂ hm₂
  obtain ⟨_, hcomp₁⟩ := id hm₁.isCompatible
  obtain ⟨_, hcomp'⟩ := id hm'.isCompatible
  have hl₁ := isLocalModification_iff.2 ⟨_, _, _, _, _, _, hm₁⟩
  have hl := isLocalModification_iff.2 ⟨_, _, _, _, _, _, hm⟩
  have hl' := isLocalModification_iff.2 ⟨_, _, _, _, _, _, hm'⟩
  refine ⟨G₁, hG₁, θ₁, G', hG', θ', hs', hcomp₁, hl₁.exists_omega_ne_int,
    fun U hU => hm₁.restrict_eq_of_disjoint
      ((hd₁.mono_right (image_subset_range χ₁ _)).mono_left hU),
    fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨y, hy⟩ := exists_isCGPInvariant hv.not_four_dvd ⟨X.manifold, G', hG', θ'⟩ hv.1 hcomp'
      hl'.exists_omega_ne_int
    exact (hv.eq_of_modified_twice hl hl' hy).symm ▸ hy
  · obtain ⟨y, hy⟩ := exists_isCGPInvariant hv.not_four_dvd ⟨Y₁.manifold, G₁, hG₁, θ₁⟩ hv.1
      hcomp₁ hl₁.exists_omega_ne_int
    exact (hv.eq_of_isLocalModification hl₁ hy).symm ▸ hy

omit f in
/-- A projective strand outside the ball gives the second piece a modification with a class that
has a non-integral value. -/
private theorem exists_modified₂ (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) (hY₂ : Y₂.IsCompatible)
    (hp₂ : ∃ e, Projective (Y₂.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₂.graph.domain e), Y₂.graph.curve e s ∉ φ₂ '' closedBall 0 4) :
    ∃ (Q W : UnrolledWeightModule r)
      (f₂ : CouponColour (UnrolledWeightModule r) [(Q, true)]
        [(highestWeightModule r (1 / 2), true), (W, true)])
      (g₂ : CouponColour (UnrolledWeightModule r) [(highestWeightModule r (1 / 2), true), (W, true)]
        [(Q, true)])
      (χ : E3 → Y₂.manifold.carrier)
      (G₂ : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) Y₂.manifold.carrier) (hG₂ : G₂.numEnds = 0)
      (θ₂ : singularHomology 1 ↥G₂.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      Y₂.IsModificationBox Q χ ∧ Disjoint (φ₂ '' closedBall 0 4) (range χ) ∧ f₂ ≫ g₂ = 𝟙 _ ∧
        (∀ d, weightDegree d Q →
          weightDegree (d - QuotientAddGroup.mk ((1 / 2 : ℂ) + r - 1)) W) ∧
        Y₂.IsModificationWith χ f₂ g₂ G₂ θ₂ ∧ IsCompatible ⟨Y₂.manifold, G₂, hG₂, θ₂⟩ ∧
        ∃ γ : C(Circle, ↥G₂.imageᶜ),
          ∀ m : ℤ, θ₂ (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ) := by
  obtain ⟨Q, χ, hχ, hd⟩ := exists_isModificationBox_off (h.chart₂.isClosed_image 4) hp₂
  have := hχ.projective
  obtain ⟨W, f₂, g₂, hfg, hW⟩ := exists_modificationCoupons (1 / 2) Q
  obtain ⟨G₂, θ₂, hm⟩ := hχ.exists_isModificationWith_of_weightDegree hY₂ f₂ g₂ half_ne_intCast
    hfg hW
  obtain ⟨hG₂, hcomp⟩ := id hm.isCompatible
  exact ⟨Q, W, f₂, g₂, χ, G₂, hG₂, θ₂, hχ, hd, hfg, hW, hm, hcomp,
    (isLocalModification_iff.2 ⟨_, _, _, _, _, _, hm⟩).exists_omega_ne_int⟩

/-- **Cutting at any degrees.** If the bundle has a projective end and maps to the unit by the
multiples of `f` only, two sums with one second piece whose first pieces show drawings that
evaluate to `f`, all pieces with projective strands that leave the balls, have values as the
first pieces. -/
theorem value_cut_of_projective (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (h' : X'.IsSphereSum Y₁' Y₂ φ₁' φ₂ e₁' e₂' t x')
    (hc₂ : ConnectedSpace Y₂.manifold.carrier) (hY₂ : Y₂.IsCompatible)
    (ht : ∃ e ∈ t, Projective e.1)
    (hp₁ : ∃ e, Projective (Y₁.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₁.graph.domain e), Y₁.graph.curve e s ∉ φ₁ '' closedBall 0 4)
    (hp₁' : ∃ e, Projective (Y₁'.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₁'.graph.domain e), Y₁'.graph.curve e s ∉ φ₁' '' closedBall 0 4)
    (hp₂ : ∃ e, Projective (Y₂.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₂.graph.domain e), Y₂.graph.curve e s ∉ φ₂ '' closedBall 0 4)
    (hf : ∀ c : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      ∃ z : ℂ, c = z • f)
    (hd : IsDrawing P d) (hshow : (RibbonPicture.ofGraph Y₁.graph).restrict
      ((φ₁ ∘ ballBox) '' closedBox) = P.map (φ₁ ∘ ballBox))
    (hdf : d.eval id (fun _ _ g => g) = f)
    (hd' : IsDrawing P' d') (hshow' : (RibbonPicture.ofGraph Y₁'.graph).restrict
      ((φ₁' ∘ ballBox) '' closedBox) = P'.map (φ₁' ∘ ballBox))
    (hdf' : d'.eval id (fun _ _ g => g) = f)
    (hv : X.IsExtendedCGPInvariant v) (hv₁ : Y₁.IsExtendedCGPInvariant v₁)
    (hv' : X'.IsExtendedCGPInvariant v') (hv₁' : Y₁'.IsExtendedCGPInvariant v₁') :
    v * v₁' = v' * v₁ := by
  obtain ⟨Q, W, f₂, g₂, χ, G₂, hG₂, θ₂, hχ, hdχ, hfg, hW, hm₂, hcomp₂, hω₂⟩ :=
    h.exists_modified₂ hY₂ hp₂
  obtain ⟨G₁, hG₁, θ₁, G, hG, θ, hs, -, hω₁, hU, hX, hX₁⟩ :=
    h.exists_modified hv.2.1.1 hv₁.2.1.1 hp₁ hχ hdχ half_ne_intCast hfg hW hG₂ hm₂
  obtain ⟨G₁', hG₁', θ₁', G', hG', θ', hs', -, hω₁', hU', hX', hX₁'⟩ :=
    h'.exists_modified hv'.2.1.1 hv₁'.2.1.1 hp₁' hχ hdχ half_ne_intCast hfg hW hG₂ hm₂
  exact hs.mul_eq_mul_of_isCGPInvariant hs' hv₁.1 hv₁'.1 hc₂ hcomp₂ ht hω₁ hω₁' hω₂ hf
    hd ((hU _ (image_box_subset φ₁)).trans hshow) hdf
    hd' ((hU' _ (image_box_subset φ₁')).trans hshow') hdf'
    (hX v hv) (hX₁ v₁ hv₁) (hX' v' hv') (hX₁' v₁' hv₁')

omit f in
/-- **Vanishing at any degrees.** If the bundle has a projective end and maps to the unit by zero
only, and both pieces have projective strands that leave the balls, the sum has value zero. -/
theorem value_eq_zero_of_projective (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
    (hc₁ : ConnectedSpace Y₁.manifold.carrier) (hc₂ : ConnectedSpace Y₂.manifold.carrier)
    (hY₁ : Y₁.IsCompatible) (hY₂ : Y₂.IsCompatible) (ht : ∃ e ∈ t, Projective e.1)
    (hp₁ : ∃ e, Projective (Y₁.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₁.graph.domain e), Y₁.graph.curve e s ∉ φ₁ '' closedBall 0 4)
    (hp₂ : ∃ e, Projective (Y₂.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₂.graph.domain e), Y₂.graph.curve e s ∉ φ₂ '' closedBall 0 4)
    (h0 : ∀ c : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      c = 0)
    (hv : X.IsExtendedCGPInvariant v) : v = 0 := by
  obtain ⟨Q, W, f₂, g₂, χ, G₂, hG₂, θ₂, hχ, hdχ, hfg, hW, hm₂, hcomp₂, hω₂⟩ :=
    h.exists_modified₂ hY₂ hp₂
  obtain ⟨G₁, hG₁, θ₁, G, hG, θ, hs, hcomp₁, hω₁, -, hX, -⟩ :=
    h.exists_modified hv.2.1.1 hY₁ hp₁ hχ hdχ half_ne_intCast hfg hW hG₂ hm₂
  exact hs.eq_zero_of_isCGPInvariant hc₁ hc₂ hcomp₁ hcomp₂ ht hω₁ hω₂ h0 (hX v hv)

end IsSphereSum

end Canon.ColouredTriple

end
