import Canon.Published3.Khovanov.ChainDecomposition
import Canon.Published3.Khovanov.ChainObject.Sanity

/-!
# Tests for the chain objects of the complex of a tangle diagram

The summands of the decomposition are those of the library's inclusions of the resolutions, so every
element of a chain group is in one way a sum of elements of the groups of the resolutions; the
lowest and the highest chain object belong to one resolution each, and in between the number of
summands is a binomial coefficient.
-/

namespace Published3.ChainDecompositionSanity

open CategoryTheory Limits TangleB RightGradedModuleCat KhovanovArc

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation)

/-- The bimodules of the resolutions that are summands in degree `i`. -/
noncomputable abbrev summand (i : ℤ)
    (L : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o}) :
    GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ :=
  (resolutionBimodule D (resolutionAt D L.1)).shift
    (2 * (D.xCount o : ℤ) - D.yCount o - L.1.card)

/-- **The summands are included by the library's inclusions of the resolutions.** -/
theorem ι_chainDecomposition_inv (i : ℤ)
    (L : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o})
    (v : Generator D (resolutionAt D L.1) → ℤ) :
    (biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o} =>
        (resolutionBimodule D (resolutionAt D L.1)).shift
          (2 * (D.xCount o : ℤ) - D.yCount o - L.1.card)) L ≫ (chainDecomposition D o i).inv).1 v =
      vertexInclusion D o L.1 L.2 v :=
  congrArg (fun f : summand D o i L ⟶ (tangleComplex D o).X i => f.1 v)
    (Category.comp_id (biproduct.ι (summand D o i) L))

/-- **Every element of a chain group is in exactly one way a sum of elements of the groups of the
resolutions.** -/
theorem existsUnique_sum (i : ℤ) (x : ((tangleComplex D o).X i).carrier) :
    ∃! v : ∀ L : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o},
        Generator D (resolutionAt D L.1) → ℤ,
      x = ∑ L, vertexInclusion D o L.1 L.2 (v L) := by
  let f := summand D o i
  let ev : ((⨁ f) ⟶ ⨁ f) →+ (⨁ f).carrier := AddMonoidHom.mk' (fun φ => φ.1 x) fun _ _ => rfl
  refine ⟨fun L => (biproduct.π f L).1 x, ?_, fun v hv => funext fun L => ?_⟩
  · exact ((congrArg ev (biproduct.total (f := f))).symm.trans (map_sum ev _ _))
  · let ev' : (⨁ f).carrier →+ (f L).carrier := (biproduct.π f L).1
    have h : ∀ K, ev' ((biproduct.ι f K).1 (v K)) = if K = L then v L else 0 := by
      intro K
      split_ifs with hK
      · subst hK
        exact congrArg (fun g : f K ⟶ f K => g.1 (v K)) (biproduct.ι_π_self f K)
      · exact congrArg (fun g : f K ⟶ f L => g.1 (v K)) (biproduct.ι_π_ne f hK)
    show v L = ev' x
    refine Eq.trans ?_ ((congrArg ev' hv).trans (map_sum ev' _ _)).symm
    refine Eq.symm ((Finset.sum_congr rfl fun K _ => h K).trans ?_)
    exact Finset.sum_ite_eq' _ _ _ |>.trans (if_pos (Finset.mem_univ _))

/-- A chain object with only one resolution is the bimodule of this resolution. -/
theorem nonempty_iso_of_unique {i : ℤ} (L : Finset D.Crossing) (hL : (L.card : ℤ) = i + D.xCount o)
    (h : ∀ K : Finset D.Crossing, (K.card : ℤ) = i + D.xCount o → K = L) :
    Nonempty ((tangleComplex D o).X i ≅ (resolutionBimodule D (resolutionAt D L)).shift
      (2 * (D.xCount o : ℤ) - D.yCount o - L.card)) := by
  have : Unique {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o} :=
    ⟨⟨⟨L, hL⟩⟩, fun K => Subtype.ext (h K.1 K.2)⟩
  have e : (default : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o}) = ⟨L, hL⟩ :=
    Subsingleton.elim _ _
  exact ⟨chainDecomposition D o i ≪≫ biproductUniqueIso _ ≪≫
    eqToIso (congrArg (summand D o i) e)⟩

/-- The lowest chain object is the bimodule of the resolution with `0`-resolutions only. -/
theorem lowest : Nonempty ((tangleComplex D o).X (-(D.xCount o : ℤ)) ≅
    (resolutionBimodule D fun _ => false).shift (2 * (D.xCount o : ℤ) - D.yCount o)) := by
  have h := nonempty_iso_of_unique D o (i := -(D.xCount o : ℤ)) ∅ (by simp)
    fun K hK => Finset.card_eq_zero.1 (by omega)
  rwa [show resolutionAt D ∅ = fun _ => false from funext fun k => by simp [resolutionAt],
    Finset.card_empty, Nat.cast_zero, sub_zero] at h

/-- The highest chain object is the bimodule of the resolution with `1`-resolutions only. -/
theorem highest : Nonempty ((tangleComplex D o).X (D.numCrossings - D.xCount o) ≅
    (resolutionBimodule D fun _ => true).shift
      (2 * (D.xCount o : ℤ) - D.yCount o - D.numCrossings)) := by
  have hc : (Finset.univ : Finset D.Crossing).card = D.numCrossings := Finset.card_fin _
  have h := nonempty_iso_of_unique D o (i := D.numCrossings - D.xCount o) Finset.univ
    (by rw [hc]; ring) fun K hK => Finset.card_eq_iff_eq_univ K |>.1 (by
      rw [Fintype.card_fin]; omega)
  rwa [show resolutionAt D Finset.univ = fun _ => true from funext fun k => by simp [resolutionAt],
    hc] at h

/-- The number of summands in the degree `k - x` is the number of sets of `k` crossings. -/
theorem card_summands (k : ℕ) :
    Fintype.card {L : Finset D.Crossing // (L.card : ℤ) = (k - D.xCount o : ℤ) + D.xCount o} =
      D.numCrossings.choose k := by
  have h : ∀ L : Finset D.Crossing,
      ((L.card : ℤ) = (k - D.xCount o : ℤ) + D.xCount o) ↔ L.card = k := fun L => by omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_finset_len, Fintype.card_fin]

/-- Up to the internal shift the direct sum is the object of the complex of the diagram without its
orientation. -/
theorem nonempty_iso_chainObject (i : ℤ) :
    Nonempty ((Khovanov.chainObject D (i + D.xCount o)).shift (Khovanov.internalShift D o) ≅
      ⨁ fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o} =>
        (resolutionBimodule D (resolutionAt D L.1)).shift
          (2 * (D.xCount o : ℤ) - D.yCount o - L.1.card)) :=
  (Khovanov.ChainObjectSanity.nonempty_iso_tangleComplex D o i).map fun e =>
    e ≪≫ chainDecomposition D o i

end Published3.ChainDecompositionSanity
