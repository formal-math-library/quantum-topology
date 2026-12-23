/-
Tests for `Canon.Vassiliev.KnotChordDiagram`: the chord diagram of a singular knot.
-/
import Canon.Vassiliev.KnotChordDiagram
import Canon.Vassiliev.Symbol.Sanity
import Canon.Lemmas.Vassiliev.SymbolUnique

namespace Knot

namespace MarkedSingularLink

namespace KnotChordDiagramSanity

open scoped Manifold

open ChordDiagram

variable {n : ℕ}

/-! ### The link with the chord diagram of a singular link -/

/-- The chord diagram of a singular knot is the chord diagram `Knot.MarkedSingularLink.chordDiagram`
of
the singular link with one component that it is. -/
theorem coe_knotChordDiagram
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n) :
    (K.knotChordDiagram : OnCircles 1) = K.chordDiagram := by
  unfold knotChordDiagram MarkedSingularLink.chordDiagram
  show ofEndpoints _ = ofEndpoints _
  congr 1
  funext j b
  exact Prod.ext (Subsingleton.elim _ _) rfl

/-! ### Values -/

/-- A knot, a singular knot without double points, has the chord diagram without chords. -/
theorem knotChordDiagram_of_zero
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 0) :
    (K.knotChordDiagram : OnCircles 1) = OnCircles.mk (fun _ => []) (by decide) := by
  rw [coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_of_zero K _

/-- Every singular knot with one double point has the chord diagram with one chord. -/
theorem knotChordDiagram_of_one
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1) :
    (K.knotChordDiagram : OnCircles 1) = OnCircles.mk ![[0, 0]] (by decide) := by
  rw [coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_of_one K _

/-- Two double points whose preimages alternate along the circle, in the order `a < b < c < d`
with `a`, `c` mapped to the first double point and `b`, `d` to the second, give the chord diagram
with two chords that cross. -/
theorem knotChordDiagram_cross
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2)
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 2 * Real.pi)
    (h1 : (K.branch 0 false).2 = a) (h2 : (K.branch 1 false).2 = b)
    (h3 : (K.branch 0 true).2 = c) (h4 : (K.branch 1 true).2 = d) :
    (K.knotChordDiagram : OnCircles 1) = OnCircles.mk ![[0, 1, 0, 1]] (by decide) := by
  rw [coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_cross K ha hab hbc hcd hd h1 h2 h3 h4 _

/-- Two double points whose preimages do not alternate along the circle, in the order
`a < b < c < d` with `a`, `b` mapped to the first double point and `c`, `d` to the second, give
the chord diagram with two parallel chords. -/
theorem knotChordDiagram_parallel
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2)
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 2 * Real.pi)
    (h1 : (K.branch 0 false).2 = a) (h2 : (K.branch 0 true).2 = b)
    (h3 : (K.branch 1 false).2 = c) (h4 : (K.branch 1 true).2 = d) :
    (K.knotChordDiagram : OnCircles 1) = OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by
  rw [coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_parallel K ha hab hbc hcd hd h1 h2 h3 h4 _

/-- The chord diagram tells crossing chords from parallel ones: two singular knots with two
double points and the same four preimages `a < b < c < d`, paired as `a, c` and `b, d` in `K` and
as `a, b` and `c, d` in `K'`, have different chord diagrams. -/
theorem knotChordDiagram_cross_ne_parallel
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2)
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 2 * Real.pi)
    (h1 : (K.branch 0 false).2 = a) (h2 : (K.branch 1 false).2 = b)
    (h3 : (K.branch 0 true).2 = c) (h4 : (K.branch 1 true).2 = d)
    (h1' : (K'.branch 0 false).2 = a) (h2' : (K'.branch 0 true).2 = b)
    (h3' : (K'.branch 1 false).2 = c) (h4' : (K'.branch 1 true).2 = d) :
    K.knotChordDiagram ≠ K'.knotChordDiagram := by
  intro h
  have h' := congrArg Subtype.val h
  rw [knotChordDiagram_cross K ha hab hbc hcd hd h1 h2 h3 h4,
    knotChordDiagram_parallel K' ha hab hbc hcd hd h1' h2' h3' h4'] at h'
  revert h'
  decide

/-- The circle is read in the direction of the increasing parameter. Four double points whose
eight preimages `a 0 < a 1 < … < a 7` are paired in the pattern `0, 0, 1, 2, 3, 1, 3, 2` (the
first double point is the image of `a 0` and `a 1`, the second of `a 2` and `a 5`, the third of
`a 3` and `a 7`, the fourth of `a 4` and `a 6`) give the chord diagram with that code. This
diagram is not its own mirror image. -/
theorem knotChordDiagram_chiral
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 4)
    {a : Fin 8 → ℝ} (ha : StrictMono a) (h0 : 0 ≤ a 0) (h7 : a 7 < 2 * Real.pi)
    (hK : ∀ j, (K.branch j false).2 = a (![0, 2, 3, 4] j) ∧
      (K.branch j true).2 = a (![1, 5, 7, 6] j)) :
    (K.knotChordDiagram : OnCircles 1) =
      OnCircles.mk ![[0, 0, 1, 2, 3, 1, 3, 2]] (by decide) := by
  rw [coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_chiral K ha h0 h7 hK _

/-- Running the circle in the opposite direction changes the chord diagram. Let `K` be a singular
knot as in `knotChordDiagram_chiral`, with `0 < a 0`, and let `K'` have its double points at the
parameters `2π - t` for the preimages `t` of the double points of `K`, as the knot `K` run
backwards has. Then the chord diagram of `K'` is the mirror image `2, 3, 1, 3, 2, 1, 0, 0` of the
chord diagram of `K`, and the two diagrams are different. -/
theorem knotChordDiagram_ne_of_reversed
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 4)
    {a : Fin 8 → ℝ} (ha : StrictMono a) (h0 : 0 < a 0) (h7 : a 7 < 2 * Real.pi)
    (hK : ∀ j, (K.branch j false).2 = a (![0, 2, 3, 4] j) ∧
      (K.branch j true).2 = a (![1, 5, 7, 6] j))
    (hK' : ∀ j b, (K'.branch j b).2 = 2 * Real.pi - (K.branch j b).2) :
    (K'.knotChordDiagram : OnCircles 1) =
        OnCircles.mk ![[2, 3, 1, 3, 2, 1, 0, 0]] (by decide) ∧
      K'.knotChordDiagram ≠ K.knotChordDiagram := by
  have h := Vassiliev.Sanity.chordDiagram_ne_of_reversed K K' ha h0 h7 hK hK' (by decide)
  rw [← coe_knotChordDiagram, ← coe_knotChordDiagram] at h
  exact ⟨h.1, fun he => h.2 (congrArg Subtype.val he)⟩

/-! ### The chord diagram depends only on the marked circle -/

/-- The chord diagram does not depend on the real parameters chosen for the preimages of the
double points: two singular knots whose preimages are the same points of the circle, with
parameters that differ by multiples of `2π`, have the same chord diagram. -/
theorem knotChordDiagram_eq_of_sameParam
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n)
    (h : ∀ j b, ∃ m : ℤ, (K.branch j b).2 - (K'.branch j b).2 = m * (2 * Real.pi)) :
    K.knotChordDiagram = K'.knotChordDiagram := by
  refine Subtype.ext ?_
  rw [coe_knotChordDiagram, coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_eq_of_sameParam K K'
    fun j b => ⟨Subsingleton.elim _ _, h j b⟩

/-- The chord diagram records the pairs of preimages, not a numbering of the double points nor an
order of the two preimages of a double point: renumbering the double points by a permutation `σ`
and exchanging the two preimages of the double points `j` with `s j` true gives the same chord
diagram. -/
theorem knotChordDiagram_eq_of_relabel
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n)
    (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (h : ∀ j b, K'.branch j b = K.branch (σ j) (xor b (s j))) :
    K'.knotChordDiagram = K.knotChordDiagram := by
  refine Subtype.ext ?_
  rw [coe_knotChordDiagram, coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_eq_of_relabel K K' σ s h

/-- The chord diagram is that of the singular knot: two markings of the same curve give the same
chord diagram. -/
theorem knotChordDiagram_eq_of_curve_eq (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n)
    (h : ∀ t, K' 0 t = K 0 t) : K'.knotChordDiagram = K.knotChordDiagram := by
  refine Subtype.ext ?_
  rw [coe_knotChordDiagram, coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_eq_of_curves_eq K K' fun i t => by
    rw [Subsingleton.elim i 0]
    exact h t

/-- The chord diagram does not change under the rotations of the circle: if the preimages of the
double points of `K'` are those of `K` turned by the angle `-c`, the chord diagrams agree. -/
theorem knotChordDiagram_eq_of_rotation
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n)
      (c : ℝ)
    (h : ∀ j b, (K'.branch j b).2 = (K.branch j b).2 - c) :
    K'.knotChordDiagram = K.knotChordDiagram := by
  refine Subtype.ext ?_
  rw [coe_knotChordDiagram, coe_knotChordDiagram]
  exact Vassiliev.Sanity.chordDiagram_eq_of_shift K K' (fun _ => c)
    fun j b => Prod.ext (Subsingleton.elim _ _) (h j b)

/-- The chord diagram does not change under a map of the circle that keeps its direction: if
`φ` is strictly increasing on `[0, 2π)` with values in `[0, 2π)`, the preimages of the double
points of `K` have their parameters in `[0, 2π)` and those of `K'` are their images under `φ`,
the chord diagrams agree. -/
theorem knotChordDiagram_eq_of_strictMonoOn
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n)
    (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Ico 0 (2 * Real.pi)))
    (hφ' : Set.MapsTo φ (Set.Ico 0 (2 * Real.pi)) (Set.Ico 0 (2 * Real.pi)))
    (hK : ∀ j b, (K.branch j b).2 ∈ Set.Ico 0 (2 * Real.pi))
    (h : ∀ j b, (K'.branch j b).2 = φ (K.branch j b).2) :
    K'.knotChordDiagram = K.knotChordDiagram := by
  have hI : ∀ x ∈ Set.Ico (0 : ℝ) (2 * Real.pi), toIcoMod Real.two_pi_pos 0 x = x :=
    fun x hx => (toIcoMod_eq_self Real.two_pi_pos).2 (by simpa using hx)
  refine Subtype.ext ?_
  unfold knotChordDiagram
  show ofEndpoints _ = ofEndpoints _
  refine EndpointsSanity.ofEndpoints_congr (fun j b => rfl) fun j b j' b' _ => ?_
  show toIcoMod Real.two_pi_pos 0 (K'.branch j b).2 ≤
      toIcoMod Real.two_pi_pos 0 (K'.branch j' b').2 ↔
    toIcoMod Real.two_pi_pos 0 (K.branch j b).2 ≤ toIcoMod Real.two_pi_pos 0 (K.branch j' b').2
  rw [h, h, hI _ (hφ' (hK j b)), hI _ (hφ' (hK j' b')), hI _ (hK j b), hI _ (hK j' b')]
  exact hφ.le_iff_le (hK j b) (hK j' b')

/-! ### Singular knots with a given chord diagram -/

/-- Every chord diagram of order `n` is the chord diagram of a singular knot in `ℝ³` with `n`
double points: the map `σ` is onto `A_n`. -/
theorem knotChordDiagram_surjective (n : ℕ) :
    Function.Surjective
      (knotChordDiagram (n := n) :
        MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n →
          {D : OnCircles 1 // D.order = n}) := by
  rintro ⟨D, hD⟩
  obtain ⟨k, K, hK⟩ := Vassiliev.Sanity.exists_chordDiagram_eq D
  have hk : k = n := by rw [← hD, ← hK, Vassiliev.Sanity.order_chordDiagram]
  subst hk
  exact ⟨K, Subtype.ext (by rw [coe_knotChordDiagram, hK])⟩

/-- Singular knots with two double points and the two chord diagrams of order two. There are
singular knots `K` and `K'` in `ℝ³` with two double points, the images of the parameters `1`
and `3`, `2` and `4` for `K`, and `1` and `2`, `3` and `4` for `K'`, such that the chord diagram
of `K` has two chords that cross and that of `K'` has two parallel chords; they are
different. -/
theorem exists_knotChordDiagram_cross_parallel :
    ∃ K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2,
      (∀ j, K.branch j false = (0, ![1, 2] j) ∧ K.branch j true = (0, ![3, 4] j)) ∧
      (∀ j, K'.branch j false = (0, ![1, 3] j) ∧ K'.branch j true = (0, ![2, 4] j)) ∧
      (K.knotChordDiagram : OnCircles 1) = OnCircles.mk ![[0, 1, 0, 1]] (by decide) ∧
      (K'.knotChordDiagram : OnCircles 1) = OnCircles.mk ![[0, 0, 1, 1]] (by decide) ∧
      K.knotChordDiagram ≠ K'.knotChordDiagram := by
  have hpi := Real.pi_gt_three
  obtain ⟨K, hK⟩ := Vassiliev.exists_singularLink_branch_eq ![3, 4] ![1, 2]
    (fun j => by fin_cases j <;> constructor <;> norm_num <;> linarith)
    (fun j => by fin_cases j <;> constructor <;> norm_num <;> linarith)
    (fun j j' h => by fin_cases j <;> fin_cases j' <;> first | rfl | (norm_num at h))
    (fun j j' h => by fin_cases j <;> fin_cases j' <;> first | rfl | (norm_num at h))
    (fun j j' => by fin_cases j <;> fin_cases j' <;> norm_num)
  obtain ⟨K', hK'⟩ := Vassiliev.exists_singularLink_branch_eq ![2, 4] ![1, 3]
    (fun j => by fin_cases j <;> constructor <;> norm_num <;> linarith)
    (fun j => by fin_cases j <;> constructor <;> norm_num <;> linarith)
    (fun j j' h => by fin_cases j <;> fin_cases j' <;> first | rfl | (norm_num at h))
    (fun j j' h => by fin_cases j <;> fin_cases j' <;> first | rfl | (norm_num at h))
    (fun j j' => by fin_cases j <;> fin_cases j' <;> norm_num)
  have e1 : (K.branch 0 false).2 = 1 := by rw [(hK 0).2]; rfl
  have e2 : (K.branch 1 false).2 = 2 := by rw [(hK 1).2]; rfl
  have e3 : (K.branch 0 true).2 = 3 := by rw [(hK 0).1]; rfl
  have e4 : (K.branch 1 true).2 = 4 := by rw [(hK 1).1]; rfl
  have e1' : (K'.branch 0 false).2 = 1 := by rw [(hK' 0).2]; rfl
  have e2' : (K'.branch 0 true).2 = 2 := by rw [(hK' 0).1]; rfl
  have e3' : (K'.branch 1 false).2 = 3 := by rw [(hK' 1).2]; rfl
  have e4' : (K'.branch 1 true).2 = 4 := by rw [(hK' 1).1]; rfl
  have h4 : (4 : ℝ) < 2 * Real.pi := by linarith
  exact ⟨K, K', fun j => ⟨(hK j).2, (hK j).1⟩, fun j => ⟨(hK' j).2, (hK' j).1⟩,
    knotChordDiagram_cross K zero_le_one (by norm_num) (by norm_num) (by norm_num) h4 e1 e2 e3 e4,
    knotChordDiagram_parallel K' zero_le_one (by norm_num) (by norm_num) (by norm_num) h4
      e1' e2' e3' e4',
    knotChordDiagram_cross_ne_parallel K K' zero_le_one (by norm_num) (by norm_num) (by norm_num)
      h4 e1 e2 e3 e4 e1' e2' e3' e4'⟩

/-- A singular knot whose chord diagram is not its own mirror image. There are singular knots
`K` and `K'` in `ℝ³` with four double points such that the double points of `K` are the images
of the parameters `1/2` and `1`, `3/2` and `3`, `2` and `4`, `5/2` and `7/2`, those of `K'` are
the images of the parameters `2π - t` for these `t`, the chord diagram of `K` has the code
`0, 0, 1, 2, 3, 1, 3, 2`, that of `K'` has the mirror code `2, 3, 1, 3, 2, 1, 0, 0`, and the two
chord diagrams are different. -/
theorem exists_knotChordDiagram_ne_reversed :
    ∃ K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 4,
      (∀ j, K.branch j false = (0, ![1 / 2, 3 / 2, 2, 5 / 2] j) ∧
        K.branch j true = (0, ![1, 3, 4, 7 / 2] j)) ∧
      (∀ j b, K'.branch j b = (0, 2 * Real.pi - (K.branch j b).2)) ∧
      (K.knotChordDiagram : OnCircles 1) =
        OnCircles.mk ![[0, 0, 1, 2, 3, 1, 3, 2]] (by decide) ∧
      (K'.knotChordDiagram : OnCircles 1) =
        OnCircles.mk ![[2, 3, 1, 3, 2, 1, 0, 0]] (by decide) ∧
      K'.knotChordDiagram ≠ K.knotChordDiagram := by
  obtain ⟨K, K', h1, h2, h3, h4, h5⟩ := Vassiliev.Sanity.exists_chordDiagram_ne_reversed
  rw [← coe_knotChordDiagram] at h3 h4 h5
  rw [← coe_knotChordDiagram] at h5
  exact ⟨K, K', h1, h2, h3, h4, fun he => h5 (congrArg Subtype.val he)⟩

end KnotChordDiagramSanity

end MarkedSingularLink

end Knot
