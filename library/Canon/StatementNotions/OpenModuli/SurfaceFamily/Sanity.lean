/-
Examples of families of Riemann surfaces with open boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Composites
import Canon.Lemmas.StatementNotions.OpenModuli.FlatStrips
import Canon.Models.StatementNotions.OpenModuli.ArcSurface
import Canon.Models.StatementNotions.OpenModuli.StripLengths

/-!
# Families of Riemann surfaces with open boundary: examples

* Discs with any number of incoming boundaries and one outgoing boundary.
* Compact surfaces with intervals in the boundary.
* Strips: the thin strip, gluing, lengths.
* Surfaces that are excluded.
* Isomorphisms.
-/

namespace StatementNotions.OpenModuli.SurfaceFamily

open ChainFactorization Set
open scoped Manifold ContDiff

universe u

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-! ### Discs -/

/-- Discs with one outgoing and any number of incoming boundaries, their free boundaries labelled in
any way. -/
theorem nonempty_disc (k : ℕ) (a : Fin (k + 1) → L) (n : ℕ) :
    Nonempty (SurfaceFamily ⟨0, k, fun i => a i.castSucc, fun i => a i.succ⟩
      (.interval (a 0) (a (Fin.last k))) n) :=
  ⟨HalfDiscs.family (α := ⟨0, k, fun i => a i.castSucc, fun i => a i.succ⟩) rfl (.standard k) a
    (fun _ => rfl) (fun _ => rfl) n⟩

/-- Intervals in the boundary of a compact Riemann surface, with coordinates about them in which
they are `[-1, 1]`, give a surface with collars: the one without the intervals. -/
theorem exists_of_arcCoordinates {S : DBraneSurface.Ordinary (noThin α β)} (κ : ArcCoordinates S)
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (n : ℕ) :
    ∃ (X : SurfaceFamily α β n) (j : X.carrier → S.surface.carrier), Topology.IsOpenEmbedding j ∧
      range j = (⋃ o, range (S.surface.arcParam o))ᶜ ∧
      (∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) j x (X.J b x v) = planeI (mfderiv (𝓡∂ 2) (𝓡∂ 2) j x v)) ∧
      ∀ (x : (𝓡∂ 2).boundary X.carrier) (y : S.surface.freeBoundary), j x = y →
        X.label x = S.label y :=
  ⟨κ.family hα hβ n, Subtype.val, κ.body.isOpen.isOpenEmbedding_subtypeVal, Subtype.range_coe,
    fun _ x v => by
      have h := mfderiv_val_timesI κ.body x v
      rw [← planeI_eq_timesI] at h
      exact h,
    fun _ _ h => congrArg S.label (Subtype.ext h)⟩

/-- A surface without open boundaries is compact. -/
theorem compactSpace (X : SurfaceFamily α β n) (hα : α.numOpen = 0) (hβ : β.numOpen = 0) :
    CompactSpace X.carrier := by
  have : IsEmpty (Fin α.numOpen) := by rw [hα]; infer_instance
  have : IsEmpty (Fin β.numOpen) := by rw [hβ]; infer_instance
  have h := X.isCompact_core ((ExtendedSimplex.chart n).symm 0)
  rw [iUnion_of_empty, iUnion_of_empty, union_empty, compl_empty] at h
  exact ⟨h⟩

/-- No surface here has closed boundaries. -/
theorem isEmpty_of_numClosed_ne_zero (h : α.numClosed ≠ 0 ∨ β.numClosed ≠ 0) (n : ℕ) :
    IsEmpty (SurfaceFamily α β n) :=
  ⟨fun X => h.elim (fun h => h X.numClosed_in) fun h => h X.numClosed_out⟩

/-! ### Strips -/

/-- There is a strip whose incoming collar is its outgoing collar. -/
theorem exists_outgoing_eq_incoming (s t : L) (n : ℕ) :
    ∃ X : SurfaceFamily (.interval s t) (.interval s t) n, X.outgoing = X.incoming :=
  ⟨strip s t 1 le_rfl n, rfl⟩

/-- Such a strip has the same labels at both ends. -/
theorem eq_of_outgoing_eq_incoming {s t s' t' : L}
    (X : SurfaceFamily (.interval s t) (.interval s' t') n) (h : X.outgoing = X.incoming) :
    s = s' ∧ t = t' := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have key : ∀ z : halfAnnulus, z.1.1 0 = 0 →
      (if z.1.1 1 < 0 then s else t) = if z.1.1 1 < 0 then s' else t' := fun z hz => by
    have hb : X.incoming (0 : Fin 1) b z ∈ (𝓡∂ 2).boundary X.carrier :=
      ((X.isCollar_incoming (0 : Fin 1)).1.mem_boundary_iff b).2 (HalfDiscs.mem_boundary_iff.2 hz)
    exact (X.label_incoming (0 : Fin 1) b z ⟨_, hb⟩ rfl).symm.trans
      (X.label_outgoing (0 : Fin 1) b z ⟨_, hb⟩ (by rw [h]))
  have h2 : ∀ u : ℝ, |u| = 2 → 1 < ‖(!₂[0, u] : Plane)‖ ∧ ‖(!₂[0, u] : Plane)‖ < 8 := fun u hu => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, hu]
    norm_num
  have hs := key ⟨⟨!₂[0, -2], by simp⟩, h2 _ (by simp)⟩ (by simp)
  have ht := key ⟨⟨!₂[0, 2], by simp⟩, h2 _ (by simp)⟩ (by simp)
  rw [if_pos (by simp), if_pos (by simp)] at hs
  rw [if_neg (by simp), if_neg (by simp)] at ht
  exact ⟨hs, ht⟩

/-- A family of strips that begins with this one and ends with a longer strip, whose collars do not
agree anywhere. -/
theorem exists_outgoing_eq_incoming_ne (s t : L) :
    ∃ (X : SurfaceFamily (.interval s t) (.interval s t) 1) (b c : ExtendedSimplex 1),
      (∀ z, X.outgoing (0 : Fin 1) b z = X.incoming (0 : Fin 1) b z) ∧
        ∀ z, X.outgoing (0 : Fin 1) c z ≠ X.incoming (0 : Fin 1) c z := by
  obtain ⟨X, hX, -⟩ := exists_flatStrip (α := .interval s t) (β := .interval s t)
    ⟨.refl _, .refl _, fun _ => rfl, fun _ => rfl⟩ rfl (n := 1) (q := fun t => t.1 1)
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contMDiff).comp
      contMDiff_simplexVal)
  refine ⟨X, ⟨![1, 0], by simp⟩, ⟨![0, 1], by simp⟩, fun z => ?_, fun z h => ?_⟩
  · exact ((hX (0 : Fin 1) (0 : Fin 1) _ z z).2 ⟨rfl, by simp⟩).symm
  · have h' := ((hX (0 : Fin 1) (0 : Fin 1) _ z z).1 h.symm).2
    have h0 : z.1.1 = 0 := by
      have h2 : z.1.1 = (2 : ℝ) • z.1.1 := by simpa [one_add_one_eq_two] using h'
      rwa [two_smul, left_eq_add] at h2
    have := z.2.1
    rw [h0, norm_zero] at this
    linarith

/-- Gluing the strips `1 < |z| < 8 R` and `1 < |z| < 8 R'` gives the strip `1 < |z| < 8 R R'`. -/
theorem exists_isComposite_strip (s t : L) {R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') (n : ℕ) :
    ∃ i j, IsComposite (strip s t R hR n) (strip s t R' hR' n)
      (strip s t (R * R') (one_le_mul_of_one_le_of_one_le hR hR') n) i j :=
  ⟨_, _, isComposite_strip hR hR' n⟩

/-- Strips can be glued. -/
theorem exists_isComposite_interval (s t : L) (n : ℕ) :
    ∃ (X Y Z : SurfaceFamily (.interval s t) (.interval s t) n)
      (i : ExtendedSimplex n → X.carrier → Z.carrier)
      (j : ExtendedSimplex n → Y.carrier → Z.carrier), IsComposite X Y Z i j :=
  ⟨_, _, _, _, _, isComposite_strip one_le_two one_le_two n⟩

/-- Strips are isomorphic only if they have the same length. -/
theorem exists_isIso_strip_iff (s t : L) {R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') (n : ℕ) :
    (∃ φ, IsIso (strip s t R hR n) (strip s t R' hR' n) φ) ↔ R = R' :=
  ⟨fun ⟨_, h⟩ => eq_of_isIso_strip h, fun h => by
    subst h
    exact ⟨_, IsIso.refl _⟩⟩

/-! ### Gluing and isomorphisms -/

/-- A surface is embedded in the surfaces glued from it. -/
theorem continuous_of_isComposite {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsComposite X Y Z i j)
    (b : ExtendedSimplex n) : Continuous (i b) :=
  (h.left.1.1.isOpenEmbedding b).continuous

/-- Isomorphisms are continuous. -/
theorem continuous_of_isIso {X Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsIso X Y φ) (b : ExtendedSimplex n) :
    Continuous (φ b) :=
  (h.isSmoothEmbedding.1.isOpenEmbedding b).continuous

/-- Strips have isomorphisms, such as the identity. -/
theorem exists_isIso (s t : L) (n : ℕ) :
    ∃ (X : SurfaceFamily (.interval s t) (.interval s t) n)
      (φ : ExtendedSimplex n → X.carrier → X.carrier), IsIso X X φ :=
  ⟨strip s t 1 le_rfl n, _, IsIso.refl _⟩

/-- The surfaces glued from two given ones are isomorphic. -/
theorem exists_isIso_of_isComposite {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z Z' : SurfaceFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y.carrier → Z'.carrier} (h : IsComposite X Y Z i j)
    (h' : IsComposite X Y Z' i' j') : ∃ φ, IsIso Z Z' φ :=
  let ⟨φ, hφ, _⟩ := h.exists_isIso h' (IsIso.refl X) (IsIso.refl Y)
  ⟨φ, hφ⟩

/-- The moduli of the cylinder without open boundaries are a point. -/
theorem isExceptional_cylinder (x : Circle × unitInterval) : IsExceptional x := by
  have hn : ∀ p : Circle × unitInterval, ‖((1 + p.2 : ℝ) : ℂ) * p.1‖ = 1 + p.2 := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (by linarith [p.2.2.1])]
  let f : Circle × unitInterval → {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := fun p =>
    ⟨((1 + p.2 : ℝ) : ℂ) * p.1, by
      rw [hn]
      constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun z => ?_⟩
    · have h' : ((1 + p.2 : ℝ) : ℂ) * p.1 = ((1 + q.2 : ℝ) : ℂ) * q.1 := congrArg Subtype.val h
      have h2 : (p.2 : ℝ) = q.2 := by
        have h3 := congrArg norm h'
        rw [hn, hn] at h3
        linarith
      rw [h2] at h'
      have h4 : ((1 + q.2 : ℝ) : ℂ) ≠ 0 := by
        have := q.2.2.1
        exact_mod_cast (by linarith : (1 + q.2 : ℝ) ≠ 0)
      exact Prod.ext (Circle.ext (mul_left_cancel₀ h4 h')) (Subtype.ext h2)
    · have hz : (z.1 : ℂ) ≠ 0 := fun h => by
        have := z.2.1
        rw [h, norm_zero] at this
        linarith
      have hz' : (‖z.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
      refine ⟨(⟨z.1 / ‖z.1‖, ?_⟩, ⟨‖z.1‖ - 1, by linarith [z.2.1], by linarith [z.2.2]⟩),
        Subtype.ext ?_⟩
      · simp [Submonoid.unitSphere, hz]
      · show ((1 + (‖z.1‖ - 1) : ℝ) : ℂ) * (z.1 / ‖z.1‖) = z.1
        rw [add_sub_cancel, mul_div_cancel₀ _ hz']
  have hc : Continuous f := by fun_prop
  have e := (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf))
  refine .inr ⟨(Homeomorph.setCongr ?_).trans ((Homeomorph.Set.univ _).trans e)⟩
  exact PreconnectedSpace.connectedComponent_eq_univ x

end StatementNotions.OpenModuli.SurfaceFamily
