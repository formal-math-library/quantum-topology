/-
Tests for the transversality of holomorphic rectangles.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple.Sanity
import Canon.Lemmas.Published5.ConstantRectangle.Lines
import Canon.Published5.HolomorphicRectangle.Sanity
import Canon.Published5.RectangleFamily.Sanity
import Canon.Published5.TransverseRectangles

/-!
# Tests for the transversality of holomorphic rectangles

* Between four lines through the origin of the plane the constant maps are holomorphic rectangles of
  all heights.  In the order of the angles, where the index is one, they are regular for the complex
  structure, shown for lines at 30 degrees, and not for its opposite.  In the reversed order, where
  the index is minus one, they are not regular.
* The complex structure is a family over the rectangles between any four lines through the origin,
  with marked points in every region.  For lines at 30 degrees it is a transverse one, in the
  reversed order of the angles not.
* With a marked point on the lines it is no transverse family, though its rectangles are regular.
-/

noncomputable section

open Set
open scoped Manifold Real
open HeegaardFloer FloerAnalysis FloerAnalysis.TriangleModel

namespace Published5.TransverseRectanglesSanity

open ConcurrentLines

/-- Example. Between the lines at 0, 30, 60 and 90 degrees the complex structure has transversally
cut out moduli spaces. The constant rectangles, of index one and of all heights, are among them. -/
theorem hasRegularRectangles_lines {θ : Fin 4 → ℝ} (hθ : ∀ i, θ i = i * (π / 6)) :
    HasRegularRectangles (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace ℂ 1))
      (lines θ 0) (lines θ 1) (lines θ 2) (lines θ 3) ∧
    IsRectangleIndex (lines θ 0) (lines θ 1) (lines θ 2) (lines θ 3) (lineClass θ) 1 ∧
    ∀ h > 0, (h, ContinuousMap.const _ (pt 0)) ∈ rectangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) (lineClass θ) := by
  have hmono : StrictMono θ := fun i j hij => by
    rw [hθ, hθ]
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have := Real.pi_pos
    gcongr
  have hπ : θ 3 < θ 0 + π := by
    have h0 : θ 0 = ((0 : ℕ) : ℝ) * (π / 6) := hθ 0
    have h3 : θ 3 = ((3 : ℕ) : ℝ) * (π / 6) := hθ 3
    rw [h0, h3]
    push_cast
    linarith [Real.pi_pos]
  obtain rfl : θ = fun i : Fin 4 => (i : ℝ) * (π / 6) := funext hθ
  refine ⟨(forall_rectangleClass_iff fun _ _ hij =>
    (angle_of_strictMono hmono hπ hij).2).2 fun _ _ _ u hu => ?_,
    (isRectangleIndex_lineClass.1 hmono hπ).2 rfl, fun h hh => ?_⟩
  · rw [rectangleModuli_lineClass] at hu
    obtain ⟨h, U⟩ := u
    obtain ⟨hh, rfl⟩ := hu
    exact isRegularRectangle_lineClass hh
  · rw [rectangleModuli_lineClass]
    exact ⟨hh, rfl⟩

/-- Non-example of index minus one. Between four lines in the reversed order of their angles the
constant rectangles are holomorphic and not regular. -/
theorem not_hasRegularRectangles_of_strictAnti {θ : Fin 4 → ℝ} (hθ : StrictAnti θ)
    (hπ : θ 0 < θ 3 + π) :
    ¬ HasRegularRectangles (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace ℂ 1))
      (lines θ 0) (lines θ 1) (lines θ 2) (lines θ 3) := fun h =>
  not_isRegularRectangle_lineClass hθ hπ (h _ _ _ _ _ (-1) (by norm_num)
    ((isRectangleIndex_lineClass.2 hθ hπ).2 rfl) _ (const_mem_rectangleModuli _))

/-- Non-example of index one. In the order of the angles they are not regular for the opposite of
the complex structure. -/
theorem not_hasRegularRectangles_neg {θ : Fin 4 → ℝ} (hθ : StrictMono θ) (hπ : θ 3 < θ 0 + π) :
    ¬ HasRegularRectangles (fun _ _ x => -complexStructure (d := 1) (SymmetricProductSpace ℂ 1) x)
      (lines θ 0) (lines θ 1) (lines θ 2) (lines θ 3) := fun h =>
  not_isRegularRectangle_lineClass_neg hθ hπ (h _ _ _ _ _ 1 le_rfl
    ((isRectangleIndex_lineClass.1 hθ hπ).2 rfl) _ (const_mem_rectangleModuli _))

/-! ### Transverse families -/

/-- The union of the first two and the last two lines is that of all four. -/
theorem iUnion_append_lines (θ : Fin 4 → ℝ) :
    (⋃ k, Fin.append (lines θ 0) (lines θ 1) k ∪ Fin.append (lines θ 2) (lines θ 3) k) =
      ⋃ i, (line (θ i) : Set ℂ) := by
  refine Subset.antisymm (iUnion_subset fun k => ?_) (iUnion_subset fun i => ?_)
  · refine union_subset ?_ ?_ <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;>
      simp only [Fin.append_left, Fin.append_right] <;>
      exact subset_iUnion (fun i => (line (θ i) : Set ℂ)) _
  · fin_cases i
    · exact fun p hp => mem_iUnion.2 ⟨0, Or.inl hp⟩
    · exact fun p hp => mem_iUnion.2 ⟨1, Or.inl hp⟩
    · exact fun p hp => mem_iUnion.2 ⟨0, Or.inr hp⟩
    · exact fun p hp => mem_iUnion.2 ⟨1, Or.inr hp⟩

/-- Finitely many points meet every region between four lines. -/
theorem exists_meetsEveryRegion (θ : Fin 4 → ℝ) : ∃ B : Set ℂ, B.Finite ∧
    (∀ z ∈ B, ∀ i, z ∉ line (θ i)) ∧
    MeetsEveryRegion (Fin.append (lines θ 0) (lines θ 1)) (Fin.append (lines θ 2) (lines θ 3))
      B := by
  set f : Fin 4 → ℂ → ℝ := fun i z => (Complex.exp (-(θ i * Complex.I)) * z).im with hf
  have hline : ∀ i z, z ∈ line (θ i) ↔ f i z = 0 := fun i z => mem_line_iff_im
  set U : Set ℂ := {z | ∀ i, z ∉ line (θ i)}
  set σ : ℂ → Fin 4 → Prop := fun z i => 0 < f i z
  have hex : ∀ s : σ '' U, ∃ z ∈ U, σ z = s := fun s => s.2
  choose c hcU hc using hex
  refine ⟨range c, finite_range c, ?_, fun x hx => ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact hcU s
  · rw [iUnion_append_lines] at hx ⊢
    have hxU : x ∈ U := fun i h => hx (mem_iUnion.2 ⟨i, h⟩)
    refine ⟨_, ⟨⟨σ x, x, hxU, rfl⟩, rfl⟩, ?_⟩
    set y := c ⟨σ x, x, hxU, rfl⟩
    refine (convex_segment x y).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ x y)
      ?_ (right_mem_segment ℝ x y)
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩ hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    have h1 : a • f i x + b • f i y = 0 := by
      have := (hline i _).1 hi
      simp only [hf] at this ⊢
      rwa [mul_add, Complex.add_im, mul_smul_comm, mul_smul_comm, Complex.smul_im, Complex.smul_im]
        at this
    have h2 : f i x ≠ 0 := fun h => hxU i ((hline i x).2 h)
    have h3 : f i y ≠ 0 := fun h => (hcU _ : y ∈ U) i ((hline i y).2 h)
    have h4 : 0 < f i y ↔ 0 < f i x := iff_of_eq (congrFun (hc _) i)
    rcases lt_or_gt_of_ne h2 with h | h
    · exact (convex_Iio (0 : ℝ) h ((not_lt.1 fun h' => h.not_gt (h4.1 h')).lt_of_ne h3)
        ha hb hab).ne h1
    · exact (convex_Ioi (0 : ℝ) h (h4.2 h) ha hb hab).ne' h1

/-- Between four lines the complex structure is a family over the rectangles. -/
theorem exists_isRectangleFamily (θ : Fin 4 → ℝ) : ∃ B V,
    IsRectangleFamily (lines θ) B V NearlySymmetricPlane.planeMetric
      (fun _ _ _ => complexStructure (d := 1) (SymmetricProductSpace ℂ 1))
      (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
      fun _ _ => complexStructure (SymmetricProductSpace ℂ 1) := by
  obtain ⟨B, hB, hB', hreg⟩ := exists_meetsEveryRegion θ
  refine ⟨B, SymmetricProductSpace.mk '' ((fun p : Fin 1 → ℂ => p) ⁻¹'
    {p : Fin 1 → ℂ | ∀ i, p 0 ∉ line (θ i)}),
    RectangleFamilySanity.isRectangleFamily_iff_of_height.2 ⟨hreg, fun i j => ?_, fun _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩⟩
  refine NearlySymmetricTripleSanity.isNearlySymmetric_smul_I
    (NearlySymmetricTripleSanity.data_image_preimage continuous_id
      (fun p σ => by rw [Subsingleton.elim σ 1]; rfl)
      ⟨hB, disjoint_left.2 fun z hz hz' => ?_, ?_, ?_, ?_, disjoint_left.2 ?_,
        NearlySymmetricPlane.planeMetric_mul_I⟩)
  · obtain ⟨k, h | h⟩ := mem_iUnion.1 hz'
    exacts [hB' z hz i h, hB' z hz j h]
  · have : {p : Fin 1 → ℂ | ∀ i, p 0 ∉ line (θ i)} = ⋂ i, {p | p 0 ∈ line (θ i)}ᶜ := by
      ext p
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => ((line (θ i)).closed_of_finiteDimensional.preimage
      (continuous_apply 0)).isOpen_compl
  · rintro _ ⟨p, hp, -⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
    exact fun i => hB' _ (Subsingleton.elim k 0 ▸ hk) i
  · rintro p hp (⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩)
    exacts [hp i (hp' 0), hp j (hp' 0)]

/-- Example.  Between the lines at 0, 30, 60 and 90 degrees the complex structure is a transverse
family. -/
theorem exists_isTransverseRectangleFamily {θ : Fin 4 → ℝ} (hθ : ∀ i, θ i = i * (π / 6)) :
    ∃ B V, IsTransverseRectangleFamily (lines θ) B V NearlySymmetricPlane.planeMetric
      (fun _ _ _ => complexStructure (d := 1) (SymmetricProductSpace ℂ 1))
      (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
      fun _ _ => complexStructure (SymmetricProductSpace ℂ 1) := by
  obtain ⟨B, V, h⟩ := exists_isRectangleFamily θ
  exact ⟨B, V, h, (hasRegularRectangles_lines hθ).1⟩

/-- Non-example.  Between lines in the reversed order of their angles the complex structure is a
family over the rectangles, but not a transverse one. -/
theorem exists_isRectangleFamily_and_not_transverse {θ : Fin 4 → ℝ} (hθ : StrictAnti θ)
    (hπ : θ 0 < θ 3 + π) : ∃ B V,
      IsRectangleFamily (lines θ) B V NearlySymmetricPlane.planeMetric
        (fun _ _ _ => complexStructure (d := 1) (SymmetricProductSpace ℂ 1))
        (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) ∧
      ¬ IsTransverseRectangleFamily (lines θ) B V NearlySymmetricPlane.planeMetric
        (fun _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        fun _ _ => complexStructure (SymmetricProductSpace ℂ 1) := by
  obtain ⟨B, V, h⟩ := exists_isRectangleFamily θ
  exact ⟨B, V, h, fun H => not_hasRegularRectangles_of_strictAnti hθ hπ H.hasRegularRectangles⟩

/-- Non-example.  With a marked point on the lines there is no transverse family, whether or not the
rectangles are regular. -/
theorem not_isTransverseRectangleFamily_of_zero_mem {θ : Fin 4 → ℝ} {B : Set ℂ} (hB : 0 ∈ B)
    (V : Set (SymmetricProductSpace ℂ 1)) :
    ¬ IsTransverseRectangleFamily (lines θ) B V NearlySymmetricPlane.planeMetric
      (fun _ _ _ => complexStructure (d := 1) (SymmetricProductSpace ℂ 1))
      (fun _ _ _ _ => complexStructure (SymmetricProductSpace ℂ 1))
      (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1)) := fun H =>
  RectangleFamilySanity.not_isRectangleFamily_of_mem (i := 0) (k := 0) hB (line (θ 0)).zero_mem
    H.toIsRectangleFamily

end Published5.TransverseRectanglesSanity

end
