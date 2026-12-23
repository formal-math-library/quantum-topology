/-
Tests for the operators of extended mapping classes on the spaces of surfaces with banded points.
-/
import Canon.WRT.IntegralLattice
import Canon.WRT.MappingClassOperator
import Canon.Bordism.ExtendedSurfaceMappingClassGroup.Sanity
import Canon.WRT.BandedPoints.Sanity
import Canon.WRT.TQFT.Sanity
import Canon.Lemmas.Bordism.CollarReparam
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.Operator
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.TorusEigenvalues
import Canon.Lemmas.LinearAlgebra.WallTripleIndexRepeated
import Canon.Lemmas.Manifold.SpherePoleSwap
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.WRT.AnomalyFactor
import Canon.Lemmas.WRT.OddLevelRoots
import Canon.Lemmas.WRT.PointStateSpace.EmptyFilling
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling
import Canon.Lemmas.WRT.PointStateSpace.MappingClassAction
import Canon.Lemmas.WRT.PointStateSpace.Relabel
import Canon.Lemmas.WRT.PointStateSpace.SlidStrands
import Canon.Lemmas.WRT.PointStateSpace.Vectors
import Canon.Lemmas.WRT.PointStateSpaceEmpty
import Canon.Lemmas.WRT.SpherePoints
import Canon.Lemmas.WRT.SurfaceArc
import Canon.Lemmas.StatementNotions.WRT.GluingPairing
import Canon.Lemmas.StatementNotions.WRT.RibbonRepresentation
import Canon.Lemmas.StatementNotions.WRT.SpherePointsTurn

/-!
# Tests for `BandedPoints.IsPreserved` and the operators of extended mapping classes

* The identity preserves every system of banded points; the exchange of two spheres preserves a
  point on each exactly when the two colours agree.
* Over the empty surface, where `η` vanishes, the identity is the operator of the class of the
  identity with the integer `0`, the zero map is not, and at `A = 1` the identity is not the
  operator with the integer `1`: the integer counts.
* A representation sends the unit to the identity, and its value at a pair is an operator of the
  pair.
* A reflection of the sphere turning two intervals round does not preserve them, a slide of an
  interval along itself does, although it moves the strand; the strands of a mapping cylinder end
  at the cables read through the two ends.
* The half turn of the sphere turning two intervals round has no operator.
* An operator is unique; where the values of `θ_p` are unique (a theorem at roots of unity of
  order `2p`, and true at `A = 1`) it exists for every preserved configuration, a change of the
  integer by `m` multiplies it by `κ ^ m` and the operator of the identity with the integer `n`
  is `κ ^ n`.
* On the empty surface the operator with the integer `n` raises the weight by `n`; at `p = 5` the
  zero map is no operator and the identity is not that of the integer `1`.
* An operator carries the integral lattices into themselves.
* A representation is unique and sends the identity with the integer `n` to `κ ^ n`; on the empty
  surface one exists, and at `p = 5` the trivial homomorphism is none.
* With any banded points the operators compose by the law of the extended mapping class group,
  the integers adding up to Wall's triple index, and an inverse class gives the inverse operator.
  So where the values are unique every surface without points has its representation.
* At `p = 3` and `A = exp (π i / 3)` the values are unique with no hypothesis: there the operators
  exist on every surface with points and the representation on every surface, and on the sphere
  a half turn exchanging the poles has an operator which is bijective on a space that is not zero.
  So has the Dehn twist of the torus, and the representation of the torus acts on that space.
* The Dehn twist of the torus, for every `p` and `A`: its operator turns the band around the core
  of a solid torus once more, so it multiplies its value by `-A³` and the inverse twist by `-A⁻³`,
  and it multiplies the core coloured `i` by `(-1) ^ i A ^ (i² + 2i)`.  At odd `p ≥ 5` the operator
  is no scalar and not that of the inverse twist.
* The ribbon group of a surface without points is its extended mapping class group, with the
  correction by Wall's index; `(id, m)` is central.  A half turn exchanging two points of the
  sphere is isotopic to the identity and has another ribbon class, and a slide along an interval
  has the class of a map keeping the parametrisations.  Where the values are unique the
  representation exists for all banded points, among them two points of colour one on the sphere
  at `p = 3`, is unique, sends `(id, n)` to `κ ^ n` and preserves the pairing of the Hermitian
  form.
-/

namespace WRT.MappingClassOperatorSanity

open scoped Manifold ContDiff
open BordismB Set PointStateSpace

noncomputable section

variable {S : ExtendedSurface}

/-- Example. The identity preserves every system of banded points. -/
theorem isPreserved_refl (P : BandedPoints S) :
    P.IsPreserved (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => ⟨image_id _, rfl⟩⟩

/-- The identity keeps the parametrisations of every system of banded points. -/
theorem isCarried_refl (P : BandedPoints S) :
    P.IsCarried P (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Example. Every diffeomorphism preserves the surface without points. -/
theorem isPreserved_empty (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    (BandedPoints.empty S).IsPreserved f :=
  ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩

/-- Every diffeomorphism keeps the parametrisations of the surface without points. -/
theorem isCarried_empty (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    (BandedPoints.empty S).IsCarried (BandedPoints.empty S) f :=
  ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩

/-- Value. An involution which moves an interval off itself preserves this interval and its
image, as two banded points, exactly when their colours agree. -/
theorem isPreserved_pair_iff (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hinv : ∀ x, f (f x) = x) (γ : ℝ → S.surface.carrier) (P : BandedPoints S)
    (hcount : P.count = 2)
    (h0 : ∀ t, P.interval (Fin.cast hcount.symm 0) t = γ t)
    (h1 : ∀ t, P.interval (Fin.cast hcount.symm 1) t = f (γ t)) :
    P.IsPreserved f ↔
      P.colour (Fin.cast hcount.symm 0) = P.colour (Fin.cast hcount.symm 1) := by
  have hcases : ∀ i : Fin P.count,
      i = Fin.cast hcount.symm 0 ∨ i = Fin.cast hcount.symm 1 := fun i => by
    rcases Nat.lt_or_ge i.1 1 with h | h
    · exact Or.inl (Fin.ext (by simp; omega))
    · exact Or.inr (Fin.ext (by simp; have := i.isLt; omega))
  constructor
  · rintro ⟨σ, hcol, hint⟩
    have hle : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h := (hint (Fin.cast hcount.symm 0)).2
    rw [h0, ← h1] at h
    have hσ := (P.interval_injective _ _ _ hle _ hle h).1
    rw [← hcol (Fin.cast hcount.symm 0), ← hσ]
  · intro hc
    refine ⟨Equiv.swap (Fin.cast hcount.symm 0) (Fin.cast hcount.symm 1), fun i => ?_,
      fun i => ⟨?_, ?_⟩⟩ <;> rcases hcases i with rfl | rfl
    · rw [Equiv.swap_apply_left, hc]
    · rw [Equiv.swap_apply_right, hc]
    · rw [Equiv.swap_apply_left, funext h0, funext h1, image_image]
    · rw [Equiv.swap_apply_right, funext h0, funext h1, image_image]
      exact image_congr fun t _ => hinv _
    · rw [Equiv.swap_apply_left, h0, h1]
    · rw [Equiv.swap_apply_right, h0, h1, hinv]

/-- Value. A map which keeps the parametrisations carries the cables onto themselves, so that its
strands are straight. -/
theorem slidStrands_eq_of_isCarried {P : BandedPoints S}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (hf : P.IsCarried P f) :
    P.slidStrands f = P.strands ∧ ∀ x, f x ∈ P.cableSet ↔ x ∈ P.cableSet :=
  ⟨hf.slidStrands_eq, hf.apply_mem_cableSet_iff⟩

/-- The profile of the slide is `1` at the height `0` and `0` at the height `1`. -/
theorem slideTime_ends : BandedPoints.slideTime 0 = 1 ∧ BandedPoints.slideTime 1 = 0 := by
  constructor <;> norm_num [BandedPoints.slideTime, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.zero_of_nonpos]

/-- Value. The strands of the mapping cylinder of a map preserving the points end at the images of
the cables at the height `0`, where the boundary is read through the map, and at the cables at the
height `1`: they match the tangles glued on either side. -/
theorem mem_slidStrands_ends {P : BandedPoints S}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} (hf : P.IsPreserved f)
    (x : S.surface.carrier) :
    ((cylinderDiffeomorph S.surface).symm (⟨0, by simp⟩, x) ∈ P.slidStrands f ↔
        f.symm x ∈ P.cableSet) ∧
      ((cylinderDiffeomorph S.surface).symm (⟨1, by simp⟩, x) ∈ P.slidStrands f ↔
        x ∈ P.cableSet) := by
  obtain ⟨σ, hσ, hint⟩ := hf
  obtain ⟨hT0, hT1⟩ := slideTime_ends
  have himage : ∀ i, ∀ v ∈ Icc (-1 : ℝ) 1, ∃ a ∈ Icc (-1 : ℝ) 1,
      f (P.interval i v) = P.interval (σ i) a := fun i v hv => by
    have h : f (P.interval i v) ∈ P.interval (σ i) '' Icc (-1) 1 :=
      (hint i).1 ▸ mem_image_of_mem f (mem_image_of_mem _ hv)
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, h.symm⟩
  constructor
  · constructor
    · rintro ⟨i, i', k, u, hu, a, ha, he, hq⟩
      rw [Diffeomorph.apply_symm_apply, hT0, one_mul, add_sub_cancel, ← he] at hq
      refine BandedPoints.mem_cableSet_iff.2 ⟨i, k, u, hu, ?_⟩
      rw [show x = _ from hq, f.symm_apply_apply]
    · intro h
      obtain ⟨i, k, u, hu, hx⟩ := BandedPoints.mem_cableSet_iff.1 h
      obtain ⟨a, ha, he⟩ := himage i _ (Skein.cableStrand_mem_Icc k hu)
      refine ⟨i, σ i, k, u, hu, a, ha, he, ?_⟩
      rw [Diffeomorph.apply_symm_apply, hT0, one_mul, add_sub_cancel, ← he, hx,
        f.apply_symm_apply]
  · constructor
    · rintro ⟨i, i', k, u, hu, a, ha, he, hq⟩
      rw [Diffeomorph.apply_symm_apply, hT1, zero_mul, add_zero] at hq
      have hv := Skein.cableStrand_mem_Icc k hu
      obtain ⟨a', ha', he'⟩ := himage i _ hv
      obtain ⟨rfl, -⟩ := P.interval_injective _ _ a ha a' ha' (he.symm.trans he')
      refine BandedPoints.mem_cableSet_iff.2 ⟨σ i, finCongr (hσ i).symm k, u, hu, ?_⟩
      rw [show x = _ from hq]
      exact congrArg _ (Skein.cableStrand_congr (hσ i).symm rfl u).symm
    · intro h
      obtain ⟨i', k, u, hu, hx⟩ := BandedPoints.mem_cableSet_iff.1 h
      obtain ⟨i, rfl⟩ := σ.surjective i'
      have hk := Skein.cableStrand_congr (hσ i) (k := k) (k' := finCongr (hσ i) k) rfl u
      obtain ⟨a, ha, he⟩ := himage i _ (Skein.cableStrand_mem_Icc (finCongr (hσ i) k) hu)
      refine ⟨i, σ i, _, u, hu, a, ha, he, ?_⟩
      rw [Diffeomorph.apply_symm_apply, hT1, zero_mul, add_zero, ← hk, hx]

/-- Example. Only the direction counts, not the parametrisation: on the sphere with a banded
point of colour one a slide of the interval along itself preserves the point and does not carry
its strand onto itself. -/
theorem exists_isPreserved_not_isCarried :
    ∃ (P : BandedPoints extendedTwoSphere)
      (f : extendedTwoSphere.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ extendedTwoSphere.surface.carrier),
      extendedTwoSphere.surface.orientation.Preserves extendedTwoSphere.surface.orientation f ∧
        P.IsPreserved f ∧ ¬ P.IsCarried P f ∧ ∃ x ∈ P.cableSet, f x ∉ P.cableSet := by
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  let P := BandedPointsSanity.onePoint γ 1 h1 h2 h3
  let φ : ℝ → ℝ := fun u => u + (1 - u ^ 2) / 4
  have hd : ∀ u, HasDerivAt φ (1 - u / 2) u := fun u => by
    have h := (hasDerivAt_id u).add ((((hasDerivAt_id u).pow 2).const_sub 1).div_const 4)
    exact h.congr_deriv (by simp; ring)
  obtain ⟨f, hf, hslide⟩ := Manifold.exists_diffeomorph_slide P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective (φ := fun _ => φ)
    (fun _ => contDiff_id.add ((contDiff_const.sub (contDiff_id.pow 2)).div_const 4))
    (fun _ u hu => by rw [(hd u).deriv]; linarith [hu.2]) (fun _ => by simp [φ])
    (fun _ => by simp [φ])
  have hmem : ∀ u ∈ Icc (-1 : ℝ) 1, φ u ∈ Icc (-1 : ℝ) 1 := fun u hu => by
    constructor <;> simp only [φ] <;> nlinarith [hu.1, hu.2]
  have hcab : ∀ y, y ∈ P.cableSet ↔ ∃ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), γ u = y := fun y => by
    have hs : ∀ (k : Fin 1) t, Skein.cableStrand 1 k t = t / 2 := fun k t => by
      fin_cases k; simp [Skein.cableStrand, Skein.cableCentre]
    rw [BandedPoints.mem_cableSet_iff]
    constructor
    · rintro ⟨i, k, t, ht, h⟩
      exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (congrArg γ (hs k t)).symm.trans h⟩
    · rintro ⟨u, hu, h⟩
      refine ⟨(0 : Fin 1), (0 : Fin 1), 2 * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      refine (congrArg γ (hs 0 (2 * u))).trans ?_
      rw [← h]; congr 1; ring
  have hx : γ (1 / 2) ∈ P.cableSet := (hcab _).2 ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hfx : f (γ (1 / 2)) ∉ P.cableSet := by
    rw [hcab]
    rintro ⟨u, hu, h⟩
    rw [show f (γ (1 / 2)) = γ (φ (1 / 2)) from hslide (0 : Fin 1) _ ⟨by norm_num, by norm_num⟩] at h
    have := h3 ⟨by linarith [hu.1], by linarith [hu.2]⟩ (hmem _ ⟨by norm_num, by norm_num⟩) h
    simp only [φ] at this
    linarith [hu.2]
  refine ⟨P, f, hf _, ⟨Equiv.refl _, fun _ => rfl, fun i => ⟨?_, ?_⟩⟩,
    fun h => hfx ((h.apply_mem_cableSet_iff _).2 hx), _, hx, hfx⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨φ t, hmem t ht, (hslide i t ht).symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hc : ContinuousOn φ (Icc (-1) 1) := fun w _ => (hd w).continuousAt.continuousWithinAt
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by norm_num) hc
        (by simpa [φ] using hu : u ∈ Icc (φ (-1)) (φ 1))
      exact ⟨_, mem_image_of_mem _ ht, hslide i t ht⟩
  · refine (hslide i _ ⟨le_rfl, by norm_num⟩).trans ?_
    simp [φ]

/-- Anti-example. On two spheres the exchange does not preserve a point of colour `0` on one and
a point of colour `2` on the other, and preserves two points of the colour `2`. -/
theorem exists_not_isPreserved_swap :
    ∃ (S : ExtendedSurface) (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (P Q : BandedPoints S), ¬ P.IsPreserved f ∧ Q.IsPreserved f := by
  obtain ⟨S, f, γ, hinv, ⟨hs, hsf⟩, ⟨hd, hdf⟩, hi, hne⟩ := SurfaceArc.exists_involution_arc
  let mkP : ℕ → BandedPoints S := fun a =>
    { count := 2
      interval := ![γ, f ∘ γ]
      colour := ![a, 2]
      contMDiffOn_interval := fun i => by fin_cases i <;> assumption
      mfderivWithin_interval_ne_zero := fun i => by fin_cases i <;> assumption
      interval_injective := fun i j t ht s hs' h => by
        fin_cases i <;> fin_cases j
        · exact ⟨rfl, hi ht hs' h⟩
        · exact absurd h (hne t ht s hs')
        · exact absurd h.symm (hne s hs' t ht)
        · exact ⟨rfl, hi ht hs' (f.injective h)⟩ }
  refine ⟨S, f, mkP 0, mkP 2, fun h => ?_, ?_⟩
  · exact absurd ((isPreserved_pair_iff f hinv γ (mkP 0) rfl (fun _ => rfl) fun _ => rfl).1 h)
      (show ¬ (0 : ℕ) = 2 by norm_num)
  · exact (isPreserved_pair_iff f hinv γ (mkP 2) rfl (fun _ => rfl) fun _ => rfl).2 rfl

/-! ### Operators over the empty surface -/

/-- The cylinder over the empty surface has no point. -/
theorem isEmpty_cylinder_empty :
    IsEmpty (BordismB.cylinder ExtendedSurface.empty.surface).carrier :=
  ⟨fun q => isEmptyElim (cylinderDiffeomorph ExtendedSurface.empty.surface q).2⟩

/-- Example. Where `η` vanishes, over the empty surface the identity is the operator of the class
of the identity with the integer `0`. -/
theorem isMappingClassOperator_id {p : ℕ} {A : ℂˣ} (hη : eta p A = 0) :
    IsMappingClassOperator p A (BandedPoints.empty ExtendedSurface.empty)
      (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
      (preserves_refl ExtendedSurface.empty.surface) 0 LinearMap.id := by
  refine ⟨isPreserved_refl _, fun F X LX hLX j₁ j₂ h _ => ?_⟩
  exact @mk_gluing_eq p A hη F
    { ExtendedBordismB.mappingCylinder
        (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
        (preserves_refl ExtendedSurface.empty.surface) with weight := 0 }
    isEmpty_cylinder_empty rfl X LX hLX j₁ j₂ h

/-- Anti-example. There the zero map is not that operator, and neither is the identity the
operator with the integer `1`: at `A = 1` the empty 3-manifolds of the weights `0` and `1` have
different vectors. -/
theorem not_isMappingClassOperator (p : ℕ) :
    (¬ IsMappingClassOperator p 1 (BandedPoints.empty ExtendedSurface.empty)
      (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
      (preserves_refl ExtendedSurface.empty.surface) 0 0) ∧
    ¬ IsMappingClassOperator p 1 (BandedPoints.empty ExtendedSurface.empty)
      (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
      (preserves_refl ExtendedSurface.empty.surface) 1 LinearMap.id := by
  let E₀ := ExtendedSurface.empty
  have hC := isEmpty_cylinder_empty
  let M : ℤ → ExtendedBordismB E₀ E₀ := fun n => ⟨emptyBordism _ _, n⟩
  have hM : ∀ n, IsEmpty (M n).toBordismB.carrier := fun _ =>
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  let L : Skein.FramedLink (𝓡∂ (2 + 1)) (M 0).toBordismB.carrier := ∅
  let F : PointFilling (BandedPoints.empty E₀) := ⟨⟨E₀, inferInstance⟩, M 0, L,
    BandedPointsSanity.isTangle_empty_of_framedLink (M 0) L⟩
  obtain ⟨e, he⟩ := BandedPointsSanity.exists_linearEquiv_stateSpace p 1 E₀
  have hkey : ∀ (n : ℤ) (T : PointStateSpace p 1 (BandedPoints.empty E₀) →ₗ[ℂ]
      PointStateSpace p 1 (BandedPoints.empty E₀)),
      IsMappingClassOperator p 1 (BandedPoints.empty E₀)
        (Diffeomorph.refl (𝓡 2) E₀.surface.carrier ∞) (preserves_refl E₀.surface) n T →
      ∃ (X : ExtendedBordismB E₀ E₀) (_ : IsEmpty X.toBordismB.carrier), X.weight = n ∧
        T (PointStateSpace.mk p 1 F) = e (StateSpace.mk p 1 X ∅) := by
    intro n T hT
    obtain ⟨X, j₁, j₂, hg⟩ := ExtendedBordismB.exists_isGluing (M 0)
      ({ ExtendedBordismB.mappingCylinder (Diffeomorph.refl (𝓡 2) E₀.surface.carrier ∞)
          (preserves_refl E₀.surface) with weight := n } : ExtendedBordismB E₀ E₀)
    have hw := hg.weight_eq_add_of_isEmpty
    have hXe : IsEmpty X.toBordismB.carrier := ⟨fun x => by
      rcases (hg.1.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, -⟩ | ⟨w, -⟩
      · exact (hM 0).false w
      · exact hC.false w⟩
    let LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier := ∅
    refine ⟨X, hXe, hw.trans (zero_add n), ?_⟩
    rw [he E₀ X ∅ (BandedPointsSanity.isTangle_empty_of_framedLink X LX)]
    exact hT.2 F X _ _ j₁ j₂ hg (Subsingleton.elim _ _)
  obtain ⟨φ, hφ⟩ := TQFTSanity.exists_linearMap_apply_mk_of_isEmpty p 1 0
  constructor
  · intro h
    obtain ⟨X, hX, hw, hv⟩ := hkey 0 0 h
    have h1 := congrArg (fun v => φ (e.symm v)) hv
    simp only [LinearMap.zero_apply, map_zero, e.symm_apply_apply, hφ E₀ X ∅, hw, add_zero,
      zpow_zero] at h1
    exact zero_ne_one h1
  · intro h
    obtain ⟨X, hX, hw, hv⟩ := hkey 1 LinearMap.id h
    have hF : PointStateSpace.mk p 1 F = e (StateSpace.mk p 1 (M 0) L) :=
      (he E₀ (M 0) L _).symm
    rw [LinearMap.id_apply, hF] at hv
    have h1 := congrArg (fun v => φ (e.symm v)) hv
    simp only [e.symm_apply_apply, hφ E₀ X ∅, hφ E₀ (M 0) L, hw, add_zero] at h1
    simp [M, kappa, eta] at h1

/-! ### Representations -/

variable {p : ℕ} {A : ℂˣ} {ρ : S.extendedMappingClassGroup →*
  (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S))}

/-- Property. In a representation the identity operator is that of the identity with the
integer `0`. -/
theorem isMappingClassOperator_one (h : IsQuantumRepresentation p A S ρ) :
    IsMappingClassOperator p A (BandedPoints.empty S)
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S.surface) 0
      LinearMap.id := by
  have h1 := h ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, preserves_refl S.surface⟩ 0
  rw [show ((ClosedOrientedManifold.IsotopyClass.mk
      (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, preserves_refl S.surface⟩ :
        ClosedOrientedManifold.OrientedDiffeo S.surface S.surface), 0) :
        S.extendedMappingClassGroup) =
      (1 : S.extendedMappingClassGroup) from rfl, map_one] at h1
  exact h1

/-- Property. Isotopic diffeomorphisms have one operator: the value of a representation on their
class. -/
theorem isMappingClassOperator_isotopic (h : IsQuantumRepresentation p A S ρ)
    {f g : ClosedOrientedManifold.OrientedDiffeo S.surface S.surface} (hfg : f.Isotopic g) (n : ℤ) :
    IsMappingClassOperator p A (BandedPoints.empty S) g.1 g.2 n
      (ρ (ClosedOrientedManifold.IsotopyClass.mk f, n)).toLinearMap := by
  rw [show ClosedOrientedManifold.IsotopyClass.mk f = ClosedOrientedManifold.IsotopyClass.mk g from
    Quot.sound hfg]
  exact h g n

/-! ### Turned intervals and straight strands -/

/-- A composite of diffeomorphisms which preserve the banded points preserves them. -/
theorem isPreserved_trans {P : BandedPoints S}
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : P.IsPreserved f) (hg : P.IsPreserved g) : P.IsPreserved (f.trans g) := by
  obtain ⟨σ, hσ, hf⟩ := hf
  obtain ⟨τ, hτ, hg⟩ := hg
  refine ⟨σ.trans τ, fun i => (hτ (σ i)).trans (hσ i), fun i => ⟨?_, ?_⟩⟩
  · show (g ∘ f) '' (P.interval i '' Icc (-1) 1) = _
    rw [image_comp, (hf i).1, (hg (σ i)).1]
    rfl
  · show g (f (P.interval i (-1))) = _
    rw [(hf i).2, (hg (σ i)).2]
    rfl

/-- A point of the incoming end is on a straight strand exactly when it is on a cable. -/
theorem inEnd_mem_strands_iff (P : BandedPoints S) (x : S.surface.carrier) :
    (BordismB.cylinder S.surface).inEnd x ∈ P.strands ↔ x ∈ P.cableSet :=
  Iff.rfl

/-- A point of the outgoing end is on a straight strand exactly when it is on a cable. -/
theorem outEnd_mem_strands_iff (P : BandedPoints S) (x : S.surface.carrier) :
    (BordismB.cylinder S.surface).outEnd x ∈ P.strands ↔ x ∈ P.cableSet :=
  Iff.rfl

open SpherePoints in
/-- A diffeomorphism which turns the intervals round does not preserve the banded points. -/
theorem not_isPreserved_turned (c : Fin 2 → ℕ) : ¬ (points c).IsPreserved (reflection 0) := by
  rintro ⟨σ, -, hint⟩
  have h := (hint (0 : Fin 2)).2
  change reflection 0 (arc 0 (-1)) = arc (σ (0 : Fin 2)) (-1) at h
  rw [reflection_zero_arc, neg_neg] at h
  obtain ⟨-, h'⟩ := arc_injective ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ h
  norm_num at h'

open SpherePoints in
/-- Anti-example. The half turn of the sphere exchanges the intervals around the poles and turns
them round, so that it has no operator on the sphere with these points, even where the colours
are zero. -/
theorem not_isMappingClassOperator_halfTurn (c : Fin 2 → ℕ) (p : ℕ) (A : ℂˣ) (n : ℤ)
    (T : PointStateSpace p A (points c) →ₗ[ℂ] PointStateSpace p A (points c)) :
    ¬ IsMappingClassOperator p A (points c) Manifold.spherePoleSwap
      Manifold.preserves_spherePoleSwap n T := by
  rintro ⟨⟨σ, -, hint⟩, -⟩
  have h : Surface.poleSwap (curve 0 (-1)) = curve (σ (0 : Fin 2)) (-1) :=
    congrArg Subtype.val (hint (0 : Fin 2)).2
  replace h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0) h
  simp [Surface.poleSwap_apply, curve] at h
  have := Real.sin_pos_of_pos_of_lt_pi (x := 1) one_pos (by linarith [Real.pi_gt_three])
  linarith

/-! ### The operators -/

section Operator

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

/-- The value of an operator on the vector of a 3-manifold: the vector of the same manifold with
the boundary read through `f` and the corrected weight. -/
theorem apply_mk {T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    {hf : S.surface.orientation.Preserves S.surface.orientation f} (hfP : P.IsCarried P f) {n : ℤ}
    (hT : IsMappingClassOperator p A P f hf n T) (F : PointFilling P) :
    T (mk p A F) = mk p A (F.mapped hf hfP n) := by
  obtain ⟨j₁, j₂, hg, hu⟩ := F.exists_isGluing_mapped hf hfP n
  exact hT.2 F (F.mapped hf hfP n).2.1 _ (F.mapped hf hfP n).2.2.2 j₁ j₂ hg
    (hfP.slidStrands_eq.symm ▸ hu)

/-- An operator carries the lattice and the lattice of the connected 3-manifolds into
themselves: the mapping cylinder adds no component. -/
theorem apply_mem_lattice {T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    {hf : S.surface.orientation.Preserves S.surface.orientation f} {n : ℤ}
    (hT : IsMappingClassOperator p A P f hf n T) :
    (∀ x ∈ lattice p A P, T x ∈ lattice p A P) ∧
      ∀ x ∈ connectedLattice p A P, T x ∈ connectedLattice p A P := by
  obtain ⟨g, hg, hgP, hiff⟩ := hT.1.exists_isCarried_operator_iff hf
  replace hT := (hiff p A n T).1 hT
  constructor
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hF, rfl⟩ := hx
      exact Submodule.subset_span ⟨F.mapped hg hgP n, hF, (apply_mk hgP hT F).symm⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [show r • x = (r : ℂ) • x from rfl, map_smul]
      exact Submodule.smul_mem _ r hx
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hF, rfl⟩ := hx
      exact Submodule.subset_span ⟨F.mapped hg hgP n, hF, (apply_mk hgP hT F).symm⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [show r • x = (r : ℂ) • x from rfl, map_smul]
      exact Submodule.smul_mem _ r hx

/-- Direction. The operator of `f` moves the boundary forwards: the point `x` of the boundary of
the 3-manifold becomes the point `f x` of the boundary of its image, at every height of the
collar. -/
theorem apply_mk_collar {T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    {hf : S.surface.orientation.Preserves S.surface.orientation f} (hfP : P.IsCarried P f) {n : ℤ}
    (hT : IsMappingClassOperator p A P f hf n T) (F : PointFilling P) :
    ∃ w, T (mk p A F) = mk p A (F.relabelOut hf hfP w) ∧
      ∀ t x, (F.relabelOut hf hfP w).2.1.toBordismB.outCollar (t, f x) =
        F.2.1.toBordismB.outCollar (t, x) :=
  ⟨_, apply_mk hfP hT F, fun t x =>
    congrArg (fun y => F.2.1.toBordismB.outCollar (t, y)) (f.symm_apply_apply x)⟩

/-- Composition. The operator of `g` after that of `f` reads the boundary through `g ∘ f`, with
some weight: the mapping classes act on the left. -/
theorem apply_apply_mk {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {T U : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    {hf : S.surface.orientation.Preserves S.surface.orientation f}
    {hg : S.surface.orientation.Preserves S.surface.orientation g}
    (hgf : S.surface.orientation.Preserves S.surface.orientation (f.trans g))
    (hfP : P.IsCarried P f) (hgP : P.IsCarried P g) {n m : ℤ}
    (hT : IsMappingClassOperator p A P f hf n T) (hU : IsMappingClassOperator p A P g hg m U)
    (F : PointFilling P) :
    ∃ w, U (T (mk p A F)) = mk p A (F.relabelOut hgf (hfP.trans hgP) w) :=
  ⟨_, by rw [apply_mk hfP hT, apply_mk hgP hU]; rfl⟩

/-- The operator of a diffeomorphism which preserves the banded points, with their directions
only, exists and is unique. -/
theorem existsUnique_operator (hu : HasUniqueValues p A)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsPreserved f)
    (n : ℤ) : ∃! T, IsMappingClassOperator p A P f hf n T := by
  obtain ⟨g, hg, hgP, hiff⟩ := hfP.exists_isCarried_operator_iff hf
  simp only [hiff]
  obtain ⟨T, hT⟩ := exists_map_mk (p := p) (A := A) (fun F : PointFilling P => F.mapped hg hgP n)
    (fun E' N K hK => by
      obtain ⟨w, hw⟩ := PointFilling.exists_isGluedValue_mapped_iff (P := P) hg hgP n N
      exact ⟨E', ⟨N.toBordismB.relabelIn g hg, w⟩, K, hK.comp_prodMap hgP,
        fun F z => hw p A F K z⟩)
    (fun F h => h.mapped hg hgP n)
  refine ⟨T, ⟨hgP.isPreserved, fun F X LX hLX j₁ j₂ hX hset => ?_⟩,
    fun T' hT' => hom_ext fun F => ?_⟩
  · obtain ⟨i₁, i₂, hX', hset'⟩ := F.exists_isGluing_mapped hg hgP n
    rw [hT]
    exact hu.mk_eq_mk_of_isGluing hX' hX hset' (hgP.slidStrands_eq ▸ hset)
  · rw [hT, apply_mk hgP hT' F]

/-- A change of the integer by `m` multiplies the operator by `κ ^ m`. -/
theorem operator_add (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {hf : S.surface.orientation.Preserves S.surface.orientation f} {n m : ℤ}
    {T T' : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    (hT : IsMappingClassOperator p A P f hf n T)
    (hT' : IsMappingClassOperator p A P f hf (n + m) T') : T' = kappa p A ^ m • T := by
  obtain ⟨g, hg, hgP, hiff⟩ := hT.1.exists_isCarried_operator_iff hf
  refine hom_ext fun F => ?_
  rw [LinearMap.smul_apply, apply_mk hgP ((hiff p A n T).1 hT),
    apply_mk hgP ((hiff p A (n + m) T').1 hT'), ← hu.mk_weight_add hκ]
  congr 1
  simp only [PointFilling.mapped, PointFilling.relabelOut]
  congr 3
  ring

/-- With the identity the weight is not corrected. -/
theorem mappedCorrection_refl (F : PointFilling P)
    (h : S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) : F.mappedCorrection h = 0 := by
  have hb : (ExtendedBordismB.mappingCylinder (S' := S) (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      h).toBordismB.pullLagrangian S.lagrangian = S.lagrangian := by
    refine (map_comap_map_outEnd_relabelIn_cylinder _ h S.lagrangian).trans ?_
    exact (congrArg (fun L => S.lagrangian.map L)
      (AlgebraicTopology.singularCohomologyB.map_id ℝ ℝ 1)).trans (Submodule.map_id _)
  rw [PointFilling.mappedCorrection, hb]
  exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _
    S.intersectionForm_apply_eq_zero

/-- **The operator of the identity with the integer `n` is the multiplication by `κ ^ n`.** -/
theorem isMappingClassOperator_refl_iff (hu : HasUniqueValues p A)
    (hκ : kappa p A ≠ 0)
    (h : S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (n : ℤ) (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P) :
    IsMappingClassOperator p A P (Diffeomorph.refl _ _ _) h n T ↔
      T = kappa p A ^ n • LinearMap.id := by
  have key : ∀ F : PointFilling P,
      mk p A (F.mapped h (isCarried_refl P) n) = kappa p A ^ n • mk p A F := fun F => by
    rw [← hu.mk_weight_add hκ]
    congr 1
    simp only [PointFilling.mapped, PointFilling.relabelOut]
    rw [mappedCorrection_refl F h, sub_zero]
    rfl
  constructor
  · intro hT
    refine hom_ext fun F => ?_
    rw [apply_mk (isCarried_refl P) hT, key]
    rfl
  · rintro rfl
    refine ⟨isPreserved_refl P, fun F X LX hLX j₁ j₂ hg hset => ?_⟩
    obtain ⟨i₁, i₂, hg', hset'⟩ := F.exists_isGluing_mapped h (isCarried_refl P) n
    show kappa p A ^ n • mk p A F = _
    rw [← key]
    exact hu.mk_eq_mk_of_isGluing hg' hg hset' ((isCarried_refl P).slidStrands_eq ▸ hset)

/-- The representation `ρ_p` is unique. -/
theorem isQuantumRepresentation_unique
    {ρ ρ' : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S))}
    (h : IsQuantumRepresentation p A S ρ) (h' : IsQuantumRepresentation p A S ρ') : ρ = ρ' := by
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨c, n⟩ := φ
  induction c using Quot.ind with | mk g => ?_
  refine LinearEquiv.toLinearMap_injective (hom_ext fun F => ?_)
  exact (apply_mk (isCarried_empty g.1) (h g n) F).trans
    (apply_mk (isCarried_empty g.1) (h' g n) F).symm

/-- The representation sends the identity with the integer `n` to `κ ^ n`. -/
theorem isQuantumRepresentation_refl (hu : HasUniqueValues p A)
    (hκ : kappa p A ≠ 0)
    {ρ : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S))}
    (h : IsQuantumRepresentation p A S ρ)
    (g : ClosedOrientedManifold.OrientedDiffeo S.surface S.surface)
    (hg : g.1 = Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (n : ℤ) :
    (ρ (ClosedOrientedManifold.IsotopyClass.mk g, n)).toLinearMap =
      kappa p A ^ n • LinearMap.id := by
  obtain ⟨g, hgo⟩ := g
  obtain rfl := hg
  exact (isMappingClassOperator_refl_iff hu hκ hgo n _).1 (h ⟨_, hgo⟩ n)

end Operator

/-! ### The empty surface -/

/-- The root `exp (π i / 5)` of order ten. -/
def root : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / 5)) (Complex.exp_ne_zero _)

theorem kappa_root_ne_zero : kappa 5 root ≠ 0 := by
  rw [kappa_of_coe_eq (r := 5) (by decide) (by norm_num) root (by simp [root])]
  exact Complex.exp_ne_zero _

theorem kappa_root_ne_one : kappa 5 root ≠ 1 := by
  rw [kappa_of_coe_eq (r := 5) (by decide) (by norm_num) root (by simp [root])]
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have h1 := congrArg Complex.im hk
  simp at h1
  have h2 : (21 : ℝ) = -20 * k := by
    field_simp at h1 ⊢
    linarith
  have h3 : (21 : ℤ) = -20 * k := by exact_mod_cast h2
  omega

/-- An operator of the identity with the integer `n` raises the weight of the empty 3-manifolds
by `n`: paired with the empty 3-manifold the vectors change from `κ ^ w` to `κ ^ (w + n)`. -/
theorem apply_emptyFilling {p : ℕ} {A : ℂˣ} {n : ℤ}
    {h : ExtendedSurface.empty.surface.orientation.Preserves
      ExtendedSurface.empty.surface.orientation (Diffeomorph.refl _ _ _)}
    {T : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty)}
    (hT : IsMappingClassOperator p A (BandedPoints.empty ExtendedSurface.empty)
      (Diffeomorph.refl _ _ _) h n T)
    (φ : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ)
    (hφ : ∀ F : PointFilling (BandedPoints.empty ExtendedSurface.empty),
      IsEmpty F.2.1.toBordismB.carrier → φ (mk p A F) = kappa p A ^ F.2.1.weight) (w : ℤ) :
    φ (T (mk p A (PointFilling.emptyFilling w))) = kappa p A ^ (w + n) := by
  rw [apply_mk (isCarried_empty _) hT, hφ _ (isEmpty_emptyBordism_carrier
    (M := ExtendedSurface.empty.surface) (N := ExtendedSurface.empty.surface))]
  show kappa p A ^ (w + n - (PointFilling.emptyFilling w).mappedCorrection h) = _
  rw [mappedCorrection_refl _ h, sub_zero]

/-- Where the values of `θ_p` are unique the operator of the identity exists on the empty surface
and raises the weight by its integer. -/
theorem exists_operator_empty (p : ℕ) (A : ℂˣ) (hu : HasUniqueValues p A) (n : ℤ)
    (h : ExtendedSurface.empty.surface.orientation.Preserves
      ExtendedSurface.empty.surface.orientation (Diffeomorph.refl _ _ _)) :
    ∃ T, IsMappingClassOperator p A (BandedPoints.empty ExtendedSurface.empty)
        (Diffeomorph.refl _ _ _) h n T ∧
      ∀ φ : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ,
        (∀ F : PointFilling (BandedPoints.empty ExtendedSurface.empty),
          IsEmpty F.2.1.toBordismB.carrier → φ (mk p A F) = kappa p A ^ F.2.1.weight) →
        ∀ w : ℤ, φ (T (mk p A (PointFilling.emptyFilling w))) = kappa p A ^ (w + n) := by
  obtain ⟨T, hT, -⟩ := existsUnique_operator hu h (isPreserved_empty _) n
  exact ⟨T, hT, fun φ hφ w => apply_emptyFilling hT φ hφ w⟩

/-- The zero map is no operator of the identity. -/
theorem not_isMappingClassOperator_zero_root (n : ℤ) :
    ¬ IsMappingClassOperator 5 root (BandedPoints.empty ExtendedSurface.empty)
      (Diffeomorph.refl _ _ _) (preserves_refl ExtendedSurface.empty.surface) n 0 := by
  intro hT
  obtain ⟨φ, hφ⟩ := exists_linearMap_mk_of_isEmpty 5 root
  have h0 := apply_emptyFilling hT φ hφ 0
  rw [LinearMap.zero_apply, map_zero] at h0
  exact zpow_ne_zero _ kappa_root_ne_zero h0.symm

/-- The identity is not the operator of the identity with the integer `1`. -/
theorem not_isMappingClassOperator_one_root :
    ¬ IsMappingClassOperator 5 root (BandedPoints.empty ExtendedSurface.empty)
      (Diffeomorph.refl _ _ _) (preserves_refl ExtendedSurface.empty.surface) 1 LinearMap.id := by
  intro hT
  obtain ⟨φ, hφ⟩ := exists_linearMap_mk_of_isEmpty 5 root
  have h0 := apply_emptyFilling hT φ hφ 0
  rw [LinearMap.id_apply, hφ _ (isEmpty_emptyBordism_carrier
    (M := ExtendedSurface.empty.surface) (N := ExtendedSurface.empty.surface))] at h0
  simp [PointFilling.emptyFilling] at h0
  exact kappa_root_ne_one h0.symm

/-- An oriented diffeomorphism of the empty surface is the identity. -/
theorem eq_refl_of_empty
    (g : ExtendedSurface.empty.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ExtendedSurface.empty.surface.carrier) : g = Diffeomorph.refl _ _ _ :=
  Diffeomorph.ext fun x => (ExtendedSurface.isEmpty_surface_empty.false x).elim

/-- Where the values of `θ_p` are unique the representation of the empty surface exists: the
integer `n` raises the weight by `n`. -/
theorem exists_representation_empty (p : ℕ) (A : ℂˣ) (hu : HasUniqueValues p A) :
    ∃ ρ : ExtendedSurface.empty.extendedMappingClassGroup →*
        (PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) ≃ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty)),
      IsQuantumRepresentation p A ExtendedSurface.empty ρ ∧
        ∀ φ : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ,
          (∀ F : PointFilling (BandedPoints.empty ExtendedSurface.empty),
            IsEmpty F.2.1.toBordismB.carrier → φ (mk p A F) = kappa p A ^ F.2.1.weight) →
          ∀ (g : ExtendedSurface.empty.extendedMappingClassGroup) (w : ℤ),
            φ (ρ g (mk p A (PointFilling.emptyFilling w))) = kappa p A ^ (w + g.2) := by
  have hP := isCarried_empty
    (Diffeomorph.refl (𝓡 2) ExtendedSurface.empty.surface.carrier ∞)
  choose T hT hT' using fun n => existsUnique_operator (P := BandedPoints.empty _) hu
    (preserves_refl ExtendedSurface.empty.surface) (isPreserved_empty _) n
  have happ : ∀ n F,
      T n (mk p A F) = mk p A (F.mapped (preserves_refl ExtendedSurface.empty.surface) hP n) :=
    fun n F => apply_mk hP (hT n) F
  have hcomp : ∀ n m F, T n (T m (mk p A F)) = T (n + m) (mk p A F) := fun n m F => by
    rw [happ m, happ n, happ (n + m)]
    congr 1
    have hc : ∀ G : PointFilling (BandedPoints.empty ExtendedSurface.empty),
        G.mappedCorrection (preserves_refl ExtendedSurface.empty.surface) = 0 := fun G =>
      mappedCorrection_refl G (preserves_refl ExtendedSurface.empty.surface)
    simp only [PointFilling.mapped, PointFilling.relabelOut]
    congr 3
    erw [hc]
    ring
  have hzero : T 0 = LinearMap.id := hom_ext fun F => by
    rw [happ]
    show mk p A _ = mk p A F
    congr 1
    simp only [PointFilling.mapped, PointFilling.relabelOut]
    rw [mappedCorrection_refl F (preserves_refl ExtendedSurface.empty.surface), add_zero, sub_zero]
    rfl
  have hmul : ∀ n m v, T n (T m v) = T (n + m) v := fun n m v =>
    LinearMap.congr_fun (hom_ext (T := T n ∘ₗ T m) (T' := T (n + m)) (hcomp n m)) v
  let e : ℤ → (PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) ≃ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty)) := fun n =>
    LinearEquiv.ofLinearMap (T n) (T (-n))
      (LinearMap.ext fun v => by rw [LinearMap.comp_apply, hmul, add_neg_cancel, hzero])
      (LinearMap.ext fun v => by rw [LinearMap.comp_apply, hmul, neg_add_cancel, hzero])
  have hsub : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      ExtendedSurface.empty.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty _ _ 1
  have hadd : ∀ g g' : ExtendedSurface.empty.extendedMappingClassGroup,
      (g * g').2 = g.2 + g'.2 := fun g g' => by
    show g.2 + g'.2 + ExtendedSurface.empty.wallIndex _ _ _ _ _ _ = g.2 + g'.2
    rw [add_eq_left]
    exact LinearMap.BilinForm.wallTripleIndex_eq_zero_of_le _ _ _ fun x _ => by
      rw [Subsingleton.elim x 0]
      exact zero_mem _
  refine ⟨MonoidHom.mk' (fun g => e g.2) fun g g' => LinearEquiv.ext fun v => ?_,
    fun f n => ?_, fun φ hφ g w => ?_⟩
  · rw [hadd]
    exact (hmul g.2 g'.2 v).symm
  · obtain ⟨f, hf⟩ := f
    obtain rfl := eq_refl_of_empty f
    exact hT n
  · exact apply_emptyFilling (hT g.2) φ hφ w

/-- The trivial homomorphism is not the representation. -/
theorem not_isQuantumRepresentation_one :
    ¬ IsQuantumRepresentation 5 root ExtendedSurface.empty 1 := fun h =>
  not_isMappingClassOperator_one_root (h ⟨_, (preserves_refl ExtendedSurface.empty.surface)⟩ 1)

/-- Anti-example. At `A = 1` the trivial homomorphism is not the representation of the empty surface
either, since the integers count. -/
theorem not_isQuantumRepresentation_trivial :
    ∀ p : ℕ, ¬ IsQuantumRepresentation p 1 ExtendedSurface.empty 1 := fun p h =>
  (not_isMappingClassOperator p).2 (h ⟨_, preserves_refl ExtendedSurface.empty.surface⟩ 1)

/-- The uniqueness hypothesis is satisfied at `A = 1`, where `η` vanishes. -/
theorem hasUniqueValues_one (p : ℕ) : HasUniqueValues p 1 :=
  HasUniqueValues.of_eta_eq_zero (by simp [eta])

/-! ### The law of the extended mapping class group -/

section Law

open ClosedOrientedManifold

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- Composition law. With any banded points the operator of `(g, k)` after that of `(f, n)` is the
operator of their product in the extended mapping class group: `f` comes first and the integer is
`k + n` plus Wall's triple index; the maps here keep the parametrisations. -/
theorem operator_comp (f g : OrientedDiffeo S.surface S.surface)
    (hfP : P.IsCarried P f.1) (hgP : P.IsCarried P g.1) {n k : ℤ}
    {T U V : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    (hT : IsMappingClassOperator p A P f.1 f.2 n T) (hU : IsMappingClassOperator p A P g.1 g.2 k U)
    (hV : IsMappingClassOperator p A P (f.trans g).1 (f.trans g).2
      (⟨IsotopyClass.mk g, k⟩ * ⟨IsotopyClass.mk f, n⟩ : S.extendedMappingClassGroup).2 V) :
    U ∘ₗ T = V := by
  refine hom_ext fun F => ?_
  rw [LinearMap.comp_apply, apply_mk hfP hT, apply_mk hgP hU,
    PointFilling.mapped_mapped f g hfP hgP F n k]
  exact (apply_mk (hfP.trans hgP) hV F).symm

/-- Value. The cocycle: the composite differs from the operator with the sum of the integers by
the power of `κ` by Wall's triple index of the three Lagrangian subspaces. -/
theorem operator_comp_cocycle (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    (f g : OrientedDiffeo S.surface S.surface)
    (hfP : P.IsCarried P f.1) (hgP : P.IsCarried P g.1) {n k : ℤ}
    {T U V : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    (hT : IsMappingClassOperator p A P f.1 f.2 n T) (hU : IsMappingClassOperator p A P g.1 g.2 k U)
    (hV : IsMappingClassOperator p A P (f.trans g).1 (f.trans g).2 (k + n) V) :
    U ∘ₗ T = kappa p A ^ S.wallIndex ((IsotopyClass.mk (f.trans g)).push S.lagrangian)
      ((IsotopyClass.mk g).push S.lagrangian) S.lagrangian
      (S.intersectionForm_push_apply_eq_zero _) (S.intersectionForm_push_apply_eq_zero _)
      S.intersectionForm_apply_eq_zero • V := by
  obtain ⟨W, hW, -⟩ := existsUnique_operator hu (f.trans g).2 (hfP.trans hgP).isPreserved
    (⟨IsotopyClass.mk g, k⟩ * ⟨IsotopyClass.mk f, n⟩ : S.extendedMappingClassGroup).2
  rw [operator_comp f g hfP hgP hT hU hW]
  exact operator_add hu hκ hV hW

/-- A diffeomorphism equal to the identity, with the integer `0`, maps every 3-manifold to
itself. -/
theorem mk_mapped_of_eq_refl {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hg : S.surface.orientation.Preserves S.surface.orientation g) (hgP : P.IsCarried P g)
    (h : g = Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (F : PointFilling P) :
    mk p A (F.mapped hg hgP 0) = mk p A F := by
  subst h
  congr 1
  simp only [PointFilling.mapped, PointFilling.relabelOut]
  rw [mappedCorrection_refl F hg, add_zero, sub_zero]
  rfl

/-- Inverse. The operator of `(f⁻¹, -n)` undoes that of `(f, n)`, with any banded points and no
hypothesis on the values. -/
theorem operator_symm_comp (f : OrientedDiffeo S.surface S.surface)
    (hfP : P.IsCarried P f.1) (hfP' : P.IsCarried P f.symm.1) {n : ℤ}
    {T U : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    (hT : IsMappingClassOperator p A P f.1 f.2 n T)
    (hU : IsMappingClassOperator p A P f.symm.1 f.symm.2 (-n) U) :
    U ∘ₗ T = LinearMap.id := by
  refine hom_ext fun F => ?_
  rw [LinearMap.comp_apply, apply_mk hfP hT, apply_mk hfP' hU,
    PointFilling.mapped_mapped f f.symm hfP hfP' F n (-n)]
  have h0 : (ExtendedMorphism.comp (Y₁ := S) (Y₂ := S) (Y₃ := S)
      (IsotopyClass.mk f.symm, -n) (IsotopyClass.mk f, n)).2 = 0 :=
    congrArg Prod.snd (ExtendedMorphism.inv_comp (Y₁ := S) (Y₂ := S) (IsotopyClass.mk f, n))
  rw [h0]
  exact mk_mapped_of_eq_refl _ _ (Diffeomorph.self_trans_symm f.1) F

/-- An operator is bijective where the values are unique. -/
theorem operator_bijective (hu : HasUniqueValues p A) (f : OrientedDiffeo S.surface S.surface)
    {n : ℤ} {T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    (hT : IsMappingClassOperator p A P f.1 f.2 n T) : Function.Bijective T := by
  obtain ⟨g₀, hg₀, hgP, hiff⟩ := hT.1.exists_isCarried_operator_iff f.2
  let g : OrientedDiffeo S.surface S.surface := ⟨g₀, hg₀⟩
  have hT' : IsMappingClassOperator p A P g.1 g.2 n T := (hiff p A n T).1 hT
  have hgP' : P.IsCarried P g.symm.1 := hgP.symm
  obtain ⟨U, hU, -⟩ := existsUnique_operator hu g.symm.2 hgP'.isPreserved (-n)
  have h1 := operator_symm_comp g hgP hgP' hT' hU
  have hU' : IsMappingClassOperator p A P g.symm.1 g.symm.2 (-n) U := hU
  have h2 : T ∘ₗ U = LinearMap.id := operator_symm_comp g.symm hgP' hgP hU' (by
    rw [neg_neg]
    exact hT')
  exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun h1),
    Function.RightInverse.surjective (LinearMap.congr_fun h2)⟩

/-- Existence. Where the values of `θ_p` are unique the representation exists on every surface
without banded points: a homomorphism on the signature extension. -/
theorem exists_representation (hu : HasUniqueValues p A) (S : ExtendedSurface) :
    ∃ ρ : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S)), IsQuantumRepresentation p A S ρ :=
  hu.exists_isQuantumRepresentation S

end Law

/-! ### The parameter `p = 3`, `A = exp (π i / 3)`, where uniqueness is elementary -/

section Three

variable (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))

include hA in
/-- At `p = 3` and `A = exp (π i / 3)` the values of `θ_p` are unique, with no hypothesis. -/
theorem hasUniqueValues_three : HasUniqueValues 3 A := fun _ _ _ _ _ _ h h' =>
  (TQFTSanity.eq_one_of_isExtendedValue_three_link A hA h).trans
    (TQFTSanity.eq_one_of_isExtendedValue_three_link A hA h').symm

include hA in
/-- Example. There every diffeomorphism preserving any banded points of any surface has exactly
one operator for each integer. -/
theorem existsUnique_operator_three {S : ExtendedSurface} {P : BandedPoints S}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsPreserved f)
    (n : ℤ) : ∃! T, IsMappingClassOperator 3 A P f hf n T :=
  existsUnique_operator (hasUniqueValues_three A hA) hf hfP n

include hA in
/-- Example. There every surface without points, of every genus, has its representation. -/
theorem exists_representation_three (S : ExtendedSurface) :
    ∃ ρ : S.extendedMappingClassGroup →* (PointStateSpace 3 A (BandedPoints.empty S) ≃ₗ[ℂ]
        PointStateSpace 3 A (BandedPoints.empty S)), IsQuantumRepresentation 3 A S ρ :=
  exists_representation (hasUniqueValues_three A hA) S

include hA in
/-- Example. The half turn of the 2-sphere exchanging the poles, which is not the identity, has
an operator, bijective on a space that is not zero; the zero map is no operator of it. -/
theorem exists_operator_halfTurn :
    ∃ (f : extendedTwoSphere.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ extendedTwoSphere.surface.carrier)
      (hf : extendedTwoSphere.surface.orientation.Preserves extendedTwoSphere.surface.orientation f)
      (T : PointStateSpace 3 A (BandedPoints.empty extendedTwoSphere) →ₗ[ℂ]
        PointStateSpace 3 A (BandedPoints.empty extendedTwoSphere)),
      f ≠ Diffeomorph.refl _ _ _ ∧
        IsMappingClassOperator 3 A (BandedPoints.empty extendedTwoSphere) f hf 0 T ∧
        Function.Bijective T ∧ T ≠ 0 ∧
        ¬ IsMappingClassOperator 3 A (BandedPoints.empty extendedTwoSphere) f hf 0 0 := by
  have hu := hasUniqueValues_three A hA
  let f : ClosedOrientedManifold.OrientedDiffeo extendedTwoSphere.surface
      extendedTwoSphere.surface := ⟨Manifold.spherePoleSwap, Manifold.preserves_spherePoleSwap⟩
  obtain ⟨T, hT, huniq⟩ := existsUnique_operator hu f.2 (isPreserved_empty f.1) 0
  have hbij := operator_bijective hu f hT
  have hη : eta 3 A ≠ 0 := by
    rw [(TQFTSanity.constants_three A hA).2.1]
    exact one_ne_zero
  obtain ⟨P, F, -, h0, hF⟩ := BandedPointsSanity.exists_point_mk_ne_zero 3 A hη
  obtain ⟨e, he⟩ := BandedPointsSanity.exists_linearEquiv_empty_of_colour_zero 3 A h0
  have hne : e (mk 3 A F) ≠ 0 := fun h => hF (e.map_eq_zero_iff.1 h)
  have hT0 : T ≠ 0 := fun h => hne (hbij.1 (by rw [h]; rfl))
  refine ⟨f.1, f.2, T, fun h => ?_, hT, hbij, hT0, fun h => hT0 (huniq 0 h).symm⟩
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
    ⟨EuclideanSpace.single 2 1, by simp⟩
  have hx : (Manifold.spherePoleSwap x).1 = x.1 := congrArg Subtype.val (DFunLike.congr_fun h x)
  rw [Manifold.spherePoleSwap_val, Surface.poleSwap_apply] at hx
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 2) hx
  simp [x] at h2
  linarith

include hA in
/-- Example at genus one. The Dehn twist of the torus has an operator, bijective on a space that
is not zero, so the zero map is none; and the torus has a representation, which sends no element
to the zero map. -/
theorem exists_operator_dehnTwist :
    ∃ (hf : flatTorus.orientation.Preserves flatTorus.orientation Manifold.FlatTorus.dehnTwist)
      (T : PointStateSpace 3 A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
        PointStateSpace 3 A (BandedPoints.empty flatTorusExtended)),
      Manifold.FlatTorus.dehnTwist ≠ Diffeomorph.refl _ _ _ ∧
        IsMappingClassOperator 3 A (BandedPoints.empty flatTorusExtended)
          Manifold.FlatTorus.dehnTwist hf 0 T ∧
        Function.Bijective T ∧ T ≠ 0 ∧
        ¬ IsMappingClassOperator 3 A (BandedPoints.empty flatTorusExtended)
          Manifold.FlatTorus.dehnTwist hf 0 0 ∧
        ∃ ρ, IsQuantumRepresentation 3 A flatTorusExtended ρ ∧
          ∀ φ : flatTorusExtended.extendedMappingClassGroup, (ρ φ).toLinearMap ≠ 0 := by
  have hu := hasUniqueValues_three A hA
  obtain ⟨F, φ, -, hone, -⟩ := BandedPointsSanity.exists_torus_functional_three A hA
  have hne : mk 3 A F ≠ 0 := fun h => one_ne_zero (α := ℂ) (by rw [← hone, h, map_zero])
  let f : ClosedOrientedManifold.OrientedDiffeo flatTorusExtended.surface
      flatTorusExtended.surface :=
    ⟨Manifold.FlatTorus.dehnTwist, Manifold.FlatTorus.preserves_dehnTwist⟩
  obtain ⟨T, hT, huniq⟩ := existsUnique_operator hu f.2 (isPreserved_empty f.1) 0
  have hbij := operator_bijective hu f hT
  have hT0 : T ≠ 0 := fun h => hne (hbij.1 (by rw [h]; rfl))
  obtain ⟨ρ, hρ⟩ := exists_representation_three A hA flatTorusExtended
  refine ⟨f.2, T, fun h => ?_, hT, hbij, hT0, fun h => hT0 (huniq 0 h).symm, ρ, hρ,
    fun ψ h => hne ((ρ ψ).injective ((LinearMap.congr_fun h (mk 3 A F)).trans (map_zero _).symm))⟩
  have h2 := congrArg (fun g => g (Manifold.FlatTorus.proj (Manifold.FlatTorus.pt 0 (1 / 2)))) h
  simp only [Manifold.FlatTorus.dehnTwist_proj, Diffeomorph.coe_refl, id_eq] at h2
  obtain ⟨z, hz⟩ := (Manifold.FlatTorus.proj_eq_proj_iff.1 h2) 0
  simp [Manifold.FlatTorus.pt] at hz
  have : (2 * z : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * z : ℝ) = -1)
  omega

end Three

/-! ### The Dehn twist of the torus -/

section Twist

open Manifold.FlatTorus FurtherTheory.TwistEigenvalue

/-- Value, for every `p` and `A`. The torus bounds a solid torus `H` with bands `core k` around its
core, turning `k` times, such that every operator of the Dehn twist carries the vector of `core k`
to that of `core (k + 1)` and every operator of the inverse twist to that of `core (k - 1)`; the
weight goes up by the integer `n`. The gluing with the other solid torus of the 3-sphere is a
functional with the value `κ ^ m η (-A³) ^ k (-A² - A⁻²)` on `core k`, so the twist multiplies it by
`-A³`; the cylinder of the inverse map, or the cylinder with the other orientation, would multiply
it by `-A⁻³`. -/
theorem exists_apply_framedCore :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus)
      (core : ℤ → Skein.FramedLink (𝓡∂ (2 + 1)) H.carrier),
      ∀ (p : ℕ) (A : ℂˣ),
        (∀ (n : ℤ) (T : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
            PointStateSpace p A (BandedPoints.empty flatTorusExtended)),
          IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist
            preserves_dehnTwist n T → ∀ m k : ℤ,
          T (mk p A (torusFilling H m (core k))) =
            mk p A (torusFilling H (m + n) (core (k + 1)))) ∧
        (∀ (n : ℤ) (T : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
            PointStateSpace p A (BandedPoints.empty flatTorusExtended)),
          IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist.symm
            preserves_dehnTwist.diffeomorph_symm n T → ∀ m k : ℤ,
          T (mk p A (torusFilling H m (core k))) =
            mk p A (torusFilling H (m + n) (core (k - 1)))) ∧
        ∃ ℓ : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ, ∀ m k : ℤ,
          ℓ (mk p A (torusFilling H m (core k))) =
            kappa p A ^ m * (eta p A * ((-(A : ℂ) ^ 3) ^ k * (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2))) := by
  obtain ⟨H, core, h⟩ := exists_apply_mk_core
  refine ⟨H, core, fun p A => ?_⟩
  obtain ⟨h₁, h₂, ℓ, hℓ, -⟩ := h p A
  refine ⟨fun n T hT m => (h₁ n T hT m).2, fun n T hT m => (h₂ n T hT m).2, ℓ, fun m k => ?_⟩
  rw [hℓ, Units.val_zpow_eq_zpow_val, coe_twistFactor_one, Units.val_inv_eq_inv_val]

variable {p : ℕ} {A : ℂˣ} {n n' : ℤ}
  {T T' : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
    PointStateSpace p A (BandedPoints.empty flatTorusExtended)}

/-- Value at odd `p ≥ 5` and a primitive `2p`-th root `A`. No operator of the Dehn twist of the
torus is a scalar, and none is an operator of the inverse twist, whatever the integers. -/
theorem dehnTwist_ne (hp : Odd p) (h5 : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hT : IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist
      preserves_dehnTwist n T) :
    (∀ c : ℂ, T ≠ c • LinearMap.id) ∧
      ¬ IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist.symm
        preserves_dehnTwist.diffeomorph_symm n' T := by
  have hne : ∀ k, 0 < k → k < 2 * p → (A : ℂ) ^ k ≠ 1 := fun k h0 h1 =>
    hA.pow_ne_one_of_pos_of_lt h0.ne' h1
  obtain ⟨hη, hκ⟩ := eta_ne_zero_and_kappa_ne_zero hp (by omega) A (Or.inl hA)
  have h4 : (A : ℂ) ^ 4 ≠ -1 := fun h => hne 8 (by norm_num) (by omega) (by
    rw [show 8 = 4 * 2 by norm_num, pow_mul, h]; norm_num)
  have h6 := hne 6 (by norm_num) (by omega)
  exact ⟨dehnTwist_ne_smul_id hT hκ hη h4 fun h => h6 (by
    rw [show 6 = 3 * 2 by norm_num, pow_mul, h]; norm_num),
    fun hT' => dehnTwist_ne_dehnTwist_symm hT hT' hκ hη h4 h6 rfl⟩

open Polynomial in
/-- **The eigenvalues of the Dehn twist.** The torus bounds a solid torus `H`, with inside the plane
without its origin times a line, such that for every `p`, `A` and every map `Φ` carrying the skeins
of `H` to their vectors the operator of the Dehn twist with the integer `0` multiplies the vector of
the core coloured `i` by `(-1) ^ i A ^ (i² + 2i)`, the twist of the colour `i`. -/
theorem apply_colouredCore :
    ∃ (o : Manifold.Orientation (𝓡 2) planeWithoutOrigin)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (ι : planeWithoutOrigin × ℝ → H.toBordismB.carrier),
      Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Function.Injective ι ∧
      (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ ∧
      ∀ (p : ℕ) (A : ℂˣ) (T : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty flatTorusExtended))
        (Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty flatTorusExtended)) (v : ℕ → PointStateSpace p A
            (BandedPoints.empty flatTorusExtended)),
        IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist
          preserves_dehnTwist 0 T → IsSkeinVectorMap H Φ →
        (∀ i : ℕ, v i = Φ (Skein.SkeinModule.map (Skein.thickenedOrientation o)
          H.toBordismB.orientation ℂ A ι (aeval (Skein.curveClass o ℂ A
            {z : planeWithoutOrigin | ‖z.1‖ = 1}) (Chebyshev.S ℂ i)))) →
        ∀ i : ℕ, T (v i) = ((-1) ^ i * (A : ℂ) ^ (i ^ 2 + 2 * i)) • v i := by
  obtain ⟨o, H, ι, hH, h₁, h₂, h₃, h₄, h⟩ := exists_apply_colouredCore
  refine ⟨o, ⟨H, 0⟩, ι, hH, h₁, h₂, h₃, h₄, fun p A T Φ v hT hΦ hv i => ?_⟩
  rw [hv, h p A 0 0 T Φ Φ hT hΦ hΦ i]
  congr 1
  simp [twistFactor]
  ring

end Twist

/-! ### The ribbon mapping class group -/

section Ribbon

open ClosedOrientedManifold StatementNotions

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- Degenerate case. Without banded points forgetting is bijective and respects products, so the
group is the extended mapping class group of the surface. -/
theorem forget_bijective_empty :
    Function.Bijective
        (RibbonExtendedClass.forget (P := BandedPoints.empty S)) ∧
      ∀ g f : RibbonExtendedClass (BandedPoints.empty S),
        (g * f).forget = g.forget * f.forget := by
  refine ⟨⟨?_, ?_⟩, RibbonExtendedClass.forget_mul⟩
  · rintro ⟨⟨f⟩, n⟩ ⟨⟨g⟩, m⟩ h
    obtain ⟨h, rfl⟩ := Prod.mk.injEq .. ▸ h
    refine Prod.ext ?_ rfl
    have : Equivalence (OrientedDiffeo.Isotopic (M := S.surface) (N := S.surface)) :=
      OrientedDiffeo.isotopic_equivalence
    obtain ⟨F, hF, h₀, h₁⟩ := (this.quot_mk_eq_iff _ _).1 h
    exact Quot.sound ⟨fun t => ⟨F t, isPreserved_empty (F t).1⟩, hF, Subtype.ext h₀, Subtype.ext h₁⟩
  · rintro ⟨⟨f⟩, n⟩
    exact ⟨(RibbonClass.mk ⟨f, isPreserved_empty f.1⟩, n), rfl⟩

/-- Degenerate case. Without banded points a homomorphism is the representation exactly when its
composite with forgetting is the representation of the ribbon group. -/
theorem isQuantumRepresentation_iff_ribbon (ρ : S.extendedMappingClassGroup →*
    (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S))) :
    IsQuantumRepresentation p A S ρ ↔
      IsRibbonQuantumRepresentation p A (BandedPoints.empty S)
        (ρ.comp (MonoidHom.mk' RibbonExtendedClass.forget
          RibbonExtendedClass.forget_mul)) :=
  ⟨fun h f n => h f.1 n, fun h f n => h ⟨f, isPreserved_empty f.1⟩ n⟩

/-- Value. Two elements with the integers zero can have a quotient in the group whose integer is
not zero, the correction by Wall's index: the group is not the direct product with the integers. -/
theorem exists_ribbon_mul_snd_ne_zero :
    ∃ (S : ExtendedSurface) (g f : RibbonExtendedClass (BandedPoints.empty S)),
      g.2 = 0 ∧ f.2 = 0 ∧ (g * f⁻¹).2 ≠ 0 := by
  obtain ⟨S, g, f, hg, hf, hne⟩ := ExtendedSurfaceMappingClassGroupSanity.exists_snd_mul_ne_zero
  obtain ⟨g, rfl⟩ := (forget_bijective_empty (S := S)).1.2 g
  obtain ⟨f, rfl⟩ := (forget_bijective_empty (S := S)).1.2 f
  refine ⟨S, g, f⁻¹, hg, neg_eq_zero.2 hf, fun h => hne ?_⟩
  rw [← RibbonExtendedClass.forget_mul]
  rwa [inv_inv] at h

/-- Extension. The classes with the identity and any integer are central and their product with
an element adds the integers. -/
theorem ribbon_central (c φ : RibbonExtendedClass P) (m : ℤ)
    (hc : c = (RibbonClass.mk (PreservingDiffeo.refl P), m)) :
    c * φ = (φ.1, m + φ.2) ∧ φ * c = (φ.1, m + φ.2) := by
  subst hc
  obtain ⟨⟨f⟩, n⟩ := φ
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · exact congrArg RibbonClass.mk (Subtype.ext (OrientedDiffeo.ext fun _ => rfl))
  · exact congrArg (fun x : S.extendedMappingClassGroup => x.2)
      (ExtendedSurfaceMappingClassGroupSanity.mk_id_mul m (IsotopyClass.mk f.1, n))
  · exact congrArg RibbonClass.mk (Subtype.ext (OrientedDiffeo.ext fun _ => rfl))
  · refine (congrArg (fun x : S.extendedMappingClassGroup => x.2)
      (ExtendedSurfaceMappingClassGroupSanity.mul_mk_id m (IsotopyClass.mk f.1, n))).trans ?_
    exact add_comm _ _

/-- Extension. Forgetting the integer respects composition and is onto the ribbon classes, and
the elements over the class of the identity are exactly the central pairs, one for each integer. -/
theorem ribbon_projection :
    Function.Surjective (fun φ : RibbonExtendedClass P => φ.1) ∧
      (∀ g f : RibbonExtendedClass P, (g * f).1 = g.1.comp f.1) ∧
      ∀ φ : RibbonExtendedClass P, φ.1 = (1 : RibbonExtendedClass P).1 ↔
        ∃! m : ℤ, φ = (RibbonClass.mk (PreservingDiffeo.refl P), m) :=
  ⟨fun c => ⟨(c, 0), rfl⟩, fun _ _ => rfl, fun φ =>
    ⟨fun h => ⟨φ.2, Prod.ext h rfl, fun _ hm => (congrArg Prod.snd hm).symm⟩,
      fun ⟨_, hm, _⟩ => (congrArg Prod.fst hm :).trans rfl⟩⟩

/-- Property. Isotopic diffeomorphisms preserving the banded points send each point to the same
point. -/
theorem ribbonClass_start {f g : PreservingDiffeo P}
    (h : RibbonClass.mk f = RibbonClass.mk g) (i : Fin P.count) :
    f.1.1 (P.interval i (-1)) = g.1.1 (P.interval i (-1)) := by
  refine congrArg (Quot.lift (fun f : PreservingDiffeo P => f.1.1 (P.interval i (-1)))
    fun f g hfg => ?_) h
  obtain ⟨F, hF, rfl, rfl⟩ := hfg
  refine isPreconnected_univ.constant_of_mapsTo
    ((finite_range fun j => P.interval j (-1)).isDiscrete)
    (f := fun t => (F t).1.1 (P.interval i (-1)))
    (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t _ => ?_) (mem_univ 0) (mem_univ 1)
  obtain ⟨σ, -, hσ⟩ := (F t).2
  exact ⟨σ i, (hσ i).2.symm⟩

open SpherePoints in
/-- Anti-example. The half turn exchanging two banded points of one colour on the sphere is
isotopic to the identity, but not through diffeomorphisms preserving the points: it gives an
element of the group which is not the unit and becomes the unit when the points are forgotten. -/
theorem exists_forget_eq_mk_ne (a : ℕ) :
    ∃ φ : RibbonExtendedClass (points fun _ => a),
      φ.forget = (1 : RibbonExtendedClass (points fun _ => a)).forget ∧ φ ≠ 1 := by
  obtain ⟨Ψ, hΨ, ho, h₀, h₁⟩ := exists_family_exchanging_arcs
  have hP : (points fun _ => a).IsPreserved (Ψ 1) := by
    have e : ∀ j : Fin 2, Equiv.swap (0 : Fin 2) 1 j = 1 - j := by decide
    refine ⟨Equiv.swap (0 : Fin 2) (1 : Fin 2), fun _ => rfl, fun i => ⟨?_,
      (h₁ i (-1)).trans (congrArg (arc · (-1)) (e i).symm)⟩⟩
    show Ψ 1 '' (arc i '' Icc (-1) 1) = arc (Equiv.swap (0 : Fin 2) 1 i) '' Icc (-1) 1
    exact ((image_image _ _ _).trans (image_congr fun t _ => h₁ i t)).trans
      (congrArg (arc · '' Icc (-1) 1) (e i).symm)
  refine ⟨(RibbonClass.mk ⟨⟨Ψ 1, ho 1⟩, hP⟩, 0), Prod.ext (Quot.sound ⟨fun t => ⟨Ψ (1 - t), ho _⟩,
    hΨ.comp ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd),
    OrientedDiffeo.ext fun x => congrArg (fun s => Ψ s x) (sub_zero 1),
    OrientedDiffeo.ext fun x => (congrArg (fun s => Ψ s x) (sub_self 1)).trans (h₀ x)⟩) rfl,
    fun h => ?_⟩
  have h' := ribbonClass_start (congrArg Prod.fst h) (0 : Fin 2)
  change Ψ 1 (arc 0 (-1)) = arc 0 (-1) at h'
  rw [h₁] at h'
  exact absurd (arc_injective ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ h').1
    (by decide : ¬ ((1 : Fin 2) - 0) = 0)

/-- Example. An element of the group is not a single map: a slide of an interval along itself,
which does not keep its parametrisation, gives the same element as a different diffeomorphism,
which does. -/
theorem exists_mk_eq_ne :
    ∃ (S : ExtendedSurface) (P : BandedPoints S) (f g : PreservingDiffeo P), f ≠ g ∧
      ∀ φ ψ : RibbonExtendedClass P, φ = (RibbonClass.mk f, 0) → ψ = (RibbonClass.mk g, 0) →
        φ * ψ⁻¹ = 1 := by
  obtain ⟨P, f, hf, hfP, hn, -⟩ := exists_isPreserved_not_isCarried
  obtain ⟨g, hg, hfg⟩ := exists_isotopic_isCarried ⟨⟨f, hf⟩, hfP⟩
  refine ⟨_, P, ⟨⟨f, hf⟩, hfP⟩, g, fun e => hn (e ▸ hg :), ?_⟩
  rintro φ ψ rfl rfl
  exact mul_inv_eq_one.2 (Prod.ext (Quot.sound hfg) rfl)

/-- Property. Diffeomorphisms in one ribbon class have the same operators. -/
theorem operator_iff_of_mk_eq {f g : PreservingDiffeo P}
    (h : RibbonClass.mk f = RibbonClass.mk g) (n : ℤ)
    (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P) :
    IsMappingClassOperator p A P f.1.1 f.1.2 n T ↔
      IsMappingClassOperator p A P g.1.1 g.1.2 n T :=
  Eq.to_iff (congrArg (Quot.lift
    (fun f : PreservingDiffeo P => IsMappingClassOperator p A P f.1.1 f.1.2 n T)
    fun _ _ h => propext (operator_iff_of_isotopic h n T)) h)

/-- The representation of the ribbon group is unique. -/
theorem isRibbonQuantumRepresentation_unique
    {ρ ρ' : RibbonExtendedClass P →*
      (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (h : IsRibbonQuantumRepresentation p A P ρ) (h' : IsRibbonQuantumRepresentation p A P ρ') :
    ρ = ρ' := by
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨⟨f⟩, n⟩ := φ
  obtain ⟨g, hg, hfg⟩ := exists_isotopic_isCarried f
  rw [show Quot.mk PreservingDiffeo.Isotopic f = RibbonClass.mk g from Quot.sound hfg]
  exact LinearEquiv.toLinearMap_injective (hom_ext fun F =>
    (apply_mk hg (h g n) F).trans (apply_mk hg (h' g n) F).symm)

/-- Value. The identity with the integer `n` acts as `κ ^ n`, so a power of it is the identity as
soon as that power of `κ` is one. -/
theorem ribbonRepresentation_central (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (h : IsRibbonQuantumRepresentation p A P ρ) (n : ℤ) :
    (ρ (RibbonClass.mk (PreservingDiffeo.refl P), n)).toLinearMap =
        kappa p A ^ n • LinearMap.id ∧
      (kappa p A ^ n = 1 → ρ (RibbonClass.mk (PreservingDiffeo.refl P), n) = 1) := by
  have key := (isMappingClassOperator_refl_iff hu hκ _ n _).1 (h (PreservingDiffeo.refl P) n)
  exact ⟨key, fun h1 => LinearEquiv.toLinearMap_injective (by rw [key, h1, one_smul]; rfl)⟩

/-- Property. An element with a power among the central elements acts with finite order where `κ`
is a root of unity: so every class of finite order does, whatever the banded points. -/
theorem ribbonRepresentation_finite_order (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (h : IsRibbonQuantumRepresentation p A P ρ) {φ : RibbonExtendedClass P} {j m : ℕ}
    {k : ℤ} (hφ : φ ^ j = (RibbonClass.mk (PreservingDiffeo.refl P), k))
    (hm : kappa p A ^ m = 1) : ρ φ ^ (j * m) = 1 := by
  have key : ∀ l : ℕ, (φ ^ j) ^ l = (RibbonClass.mk (PreservingDiffeo.refl P), (l : ℤ) * k) := by
    intro l
    induction l with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; rfl
    | succ l ih =>
      rw [pow_succ', ih]
      refine (ribbon_central _ _ k hφ).1.trans (Prod.ext rfl ?_)
      show k + (l : ℤ) * k = ((l + 1 : ℕ) : ℤ) * k
      push_cast
      ring
  rw [← map_pow, pow_mul, key m]
  refine (ribbonRepresentation_central hu hκ h _).2 ?_
  rw [zpow_mul, zpow_natCast, hm, one_zpow]

/-- Value. At `p = 5` and `A = exp (π i / 5)` the constant `κ` is a primitive root of unity of
order `20`, so that elements with a central power act with finite order there. -/
theorem isPrimitiveRoot_kappa_root : IsPrimitiveRoot (kappa 5 root) 20 := by
  rw [TQFTSanity.kappa_five_exp root (by simp [root]), Complex.exp_neg]
  refine IsPrimitiveRoot.inv ?_
  rw [show (Real.pi * Complex.I / 10 : ℂ) = 2 * Real.pi * Complex.I / ((20 : ℕ) : ℂ) by
    push_cast; ring]
  exact Complex.isPrimitiveRoot_exp 20 (by norm_num)

/-- Property. The representation preserves the pairing of the Hermitian form: two 3-manifolds
have representatives of their images whose gluing, the second reversed, has the values of the
gluing of the two. -/
theorem ribbonRepresentation_pairing
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (h : IsRibbonQuantumRepresentation p A P ρ) (φ : RibbonExtendedClass P)
    (F G : PointFilling P) :
    ∃ F' G' : PointFilling P, ρ φ (mk p A F) = mk p A F' ∧ ρ φ (mk p A G) = mk p A G' ∧
      ∀ z, F'.IsGluedValue p A G'.2.1.reverse G'.2.2.1 z ↔
        F.IsGluedValue p A G.2.1.reverse G.2.2.1 z := by
  obtain ⟨⟨f⟩, n⟩ := φ
  obtain ⟨g, hg, hfg⟩ := exists_isotopic_isCarried f
  rw [show Quot.mk PreservingDiffeo.Isotopic f = RibbonClass.mk g from Quot.sound hfg]
  exact ⟨F.mapped g.1.2 hg n, G.mapped g.1.2 hg n, apply_mk hg (h g n) F, apply_mk hg (h g n) G,
    isGluedValue_mapped_reverse_iff g.1.2 hg n p A F G⟩

/-- Property. The representation carries the lattices into themselves, with any banded points. -/
theorem ribbonRepresentation_mem_lattice
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (h : IsRibbonQuantumRepresentation p A P ρ) (φ : RibbonExtendedClass P) :
    (∀ x ∈ lattice p A P, ρ φ x ∈ lattice p A P) ∧
      ∀ x ∈ connectedLattice p A P, ρ φ x ∈ connectedLattice p A P := by
  obtain ⟨⟨f⟩, n⟩ := φ
  exact apply_mem_lattice (h f n)

/-- Property. The representation of a surface without points preserves the pairing of the
Hermitian form. -/
theorem isQuantumRepresentation_pairing {ρ : S.extendedMappingClassGroup →*
      (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S))}
    (h : IsQuantumRepresentation p A S ρ) (φ : S.extendedMappingClassGroup)
    (F G : PointFilling (BandedPoints.empty S)) :
    ∃ F' G' : PointFilling (BandedPoints.empty S),
      ρ φ (mk p A F) = mk p A F' ∧ ρ φ (mk p A G) = mk p A G' ∧
      ∀ z, F'.IsGluedValue p A G'.2.1.reverse G'.2.2.1 z ↔
        F.IsGluedValue p A G.2.1.reverse G.2.2.1 z := by
  obtain ⟨φ, rfl⟩ := (forget_bijective_empty (S := S)).1.2 φ
  exact ribbonRepresentation_pairing ((isQuantumRepresentation_iff_ribbon ρ).1 h) φ F G

/-- Existence. Where the values of `θ_p` are unique every surface with banded points has its
representation. -/
theorem exists_ribbonRepresentation (hu : HasUniqueValues p A) (P : BandedPoints S) :
    ∃ ρ, IsRibbonQuantumRepresentation p A P ρ :=
  exists_isRibbonQuantumRepresentation hu P

/-- Value. On the empty surface the element with the integer `n` raises the weights by `n`. -/
theorem exists_ribbonRepresentation_empty (p : ℕ) (A : ℂˣ) (hu : HasUniqueValues p A) :
    ∃ ρ : RibbonExtendedClass (BandedPoints.empty ExtendedSurface.empty) →*
        (PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) ≃ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty)),
      IsRibbonQuantumRepresentation p A (BandedPoints.empty ExtendedSurface.empty) ρ ∧
        ∀ φ : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ,
          (∀ F : PointFilling (BandedPoints.empty ExtendedSurface.empty),
            IsEmpty F.2.1.toBordismB.carrier → φ (mk p A F) = kappa p A ^ F.2.1.weight) →
          ∀ (g : RibbonExtendedClass (BandedPoints.empty ExtendedSurface.empty)) (w : ℤ),
            φ (ρ g (mk p A (PointFilling.emptyFilling w))) = kappa p A ^ (w + g.2) := by
  obtain ⟨ρ, hρ, hval⟩ := exists_representation_empty p A hu
  exact ⟨_, (isQuantumRepresentation_iff_ribbon ρ).1 hρ, fun φ hφ g w => hval φ hφ g.forget w⟩

/-- Anti-example. At `A = 1` the trivial homomorphism of the ribbon group of the empty surface is not
its representation. -/
theorem not_isRibbonQuantumRepresentation_trivial :
    ∀ p : ℕ, ¬ IsRibbonQuantumRepresentation p 1 (BandedPoints.empty ExtendedSurface.empty) 1 :=
  fun p h => (not_isMappingClassOperator p).2
    (h ⟨⟨_, preserves_refl ExtendedSurface.empty.surface⟩, isPreserved_empty _⟩ 1)

/-- Example. At `p = 3` and `A = exp (π i / 3)` two banded points of colour one on the sphere
have their representation, with no hypothesis, on a space that is not zero. -/
theorem exists_ribbonRepresentation_twoPoints (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ (P : BandedPoints extendedTwoSphere) (ρ : RibbonExtendedClass P →*
        (PointStateSpace 3 A P ≃ₗ[ℂ] PointStateSpace 3 A P)),
      P.count = 2 ∧ (∀ i, P.colour i = 1) ∧ IsRibbonQuantumRepresentation 3 A P ρ ∧
        ∀ φ, (ρ φ).toLinearMap ≠ 0 := by
  obtain ⟨P, F, hc, h1, hF⟩ := BandedPointsSanity.exists_twoPoints_mk_ne_zero A hA
  obtain ⟨ρ, hρ⟩ := exists_ribbonRepresentation (hasUniqueValues_three A hA) P
  exact ⟨P, ρ, hc, h1, hρ, fun φ h =>
    hF ((ρ φ).injective ((LinearMap.congr_fun h (mk 3 A F)).trans (map_zero _).symm))⟩

end Ribbon

end

end WRT.MappingClassOperatorSanity
