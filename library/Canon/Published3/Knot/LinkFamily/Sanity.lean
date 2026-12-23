/-
Tests for smooth families of links and their projections.
-/
import Canon.Knot.LinkIsotopy
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Published3.Knot.LinkFamily
import Canon.Published3.Knot.TriplePoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for `Published3.LinkFamily`

* Properties: the isotopies `Knot.Link.Isotopy` of oriented links are the families of links which
  rest near their ends; two links are isotopic exactly when a family leads from one to the other;
  every point of the link moves smoothly; two components never meet.
* Example: the curves `((u + cos 3s) cos 2s, (u + cos 3s) sin 2s, sin 3s)` for `u` from `2` to
  `3 / 2`, which start with a trefoil.
* Non-example: the same curves for `u` from `2` to `1`, because the last of them has a double point.
* The projection of a family to the plane has the points of the links, each of them once: it has no
  triple points exactly when the link has none in the sense of `Published3.HasNoTriplePoint`.
-/

namespace Published3.LinkFamilySanity

open scoped Manifold ContDiff

/-! ### Isotopies -/

/-- Property. An isotopy of oriented links, which rests near its ends, is a family of links. -/
theorem exists_linkFamily_of_isotopy {n : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (f : L.Isotopy L') :
    ∃ F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ t, F.toFun t = f.toFun t :=
  ⟨⟨fun t => f.toFun t, f.contMDiff', fun t _ => ⟨f.toFun t, rfl⟩⟩, fun _ => rfl⟩

/-- Property. Every family of links, run through at a suitable speed, is an isotopy of oriented
links. -/
theorem exists_isotopy {n : ℕ}
    (F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h0 : F.toFun 0 = L) (h1 : F.toFun 1 = L') :
    ∃ (f : L.Isotopy L') (σ : ℝ → ℝ), Monotone σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      ∀ t, f.toFun t = F.toFun (σ t) := by
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1) with hσ
  have hσ0 : ∀ t < 1 / 3, σ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ t > 1 - 1 / 3, σ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  choose G hG using fun t => F.exists_link' (σ t)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hG' : ∀ {t : ℝ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n},
      F.toFun (σ t) = K → G t = K := fun h => Knot.Link.ext fun i s => by rw [hG, h]
  have hG1 : G 1 = L' := hG' (by rw [hσ1 1 (by norm_num), h1])
  refine ⟨⟨G, fun i => ?_, ⟨1 / 3, by norm_num, fun t ht => hG' (by rw [hσ0 t ht, h0])⟩,
    ⟨1 / 3, by norm_num, fun t ht => by rw [hG1]; exact hG' (by rw [hσ1 t ht, h1])⟩, ?_⟩, σ,
    fun s t hst => Real.smoothTransition.monotone (by linarith), hσ0 0 (by norm_num),
    hσ1 1 (by norm_num), hG⟩
  · simp only [hG]
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × ℝ => (σ p.1, p.2) :=
      (((Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact (F.contMDiff' i).comp h2
  · rw [hG1]
    exact ⟨1, fun _ => id, fun _ => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun _ => rfl⟩⟩

/-- Property. Two links are isotopic exactly when a family of links leads from one to the other. -/
theorem isotopicB_iff {n : ℕ}
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.IsotopicB L' ↔ ∃ F : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      F.toFun 0 = L ∧ F.toFun 1 = L' := by
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    exact ⟨⟨fun t => F t, hF, fun t _ => ⟨F t, rfl⟩⟩, rfl, rfl⟩
  · rintro ⟨F, h0, h1⟩
    obtain ⟨f, σ, -, hσ0, hσ1, hf⟩ := exists_isotopy F h0 h1
    exact ⟨f.toFun, f.contMDiff', Knot.Link.ext fun i s => by rw [hf, hσ0, h0],
      Knot.Link.ext fun i s => by rw [hf, hσ1, h1]⟩

/-- Property. Every point of the link moves smoothly. -/
theorem contDiff_time {n : ℕ}
    (L : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (s : ℝ) : ContDiff ℝ ∞ fun t => L.toFun t i s :=
  ((L.contMDiff' i).comp (contMDiff_id.prodMk contMDiff_const)).contDiff

/-- Property. Two components never meet. -/
theorem components_disjoint
    (L : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (s s' : ℝ) : L.toFun t 0 s ≠ L.toFun t 1 s' := by
  obtain ⟨K, hK⟩ := L.exists_link' t ht
  rw [← hK]
  exact fun h => absurd (K.injective h).1 (by decide)

/-! ### The trefoil -/

/-- Example. The curves `((u + cos 3s) cos 2s, (u + cos 3s) sin 2s, sin 3s)` for `u` from `2` to
`3 / 2` are a family of knots, which starts with the trefoil. -/
theorem exists_linkFamily_trefoil :
    ∃ L : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toFun 0 = Knot.leftTrefoil ∧ ∀ t i, L.toFun t i = Knot.trefoilFamily (2 - t / 2) := by
  refine ⟨⟨fun t _ => Knot.trefoilFamily (2 - t / 2), fun i => ?_, fun t ht => ?_⟩, ?_,
    fun _ _ => rfl⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Knot.contDiff_trefoilFamily_uncurry.comp
      ((contDiff_const.sub (contDiff_fst.div_const 2)).prodMk contDiff_snd)).contMDiff
  · have hu : 1 < 2 - t / 2 := by linarith [ht.2]
    exact ⟨Knot.Link.ofContDiff (fun _ => Knot.trefoilFamily (2 - t / 2))
      (fun _ => Knot.contDiff_trefoilFamily _) (fun _ => Knot.periodic_trefoilFamily _)
      (fun _ => Knot.deriv_trefoilFamily_ne_zero hu)
      (fun i j _ _ h => ⟨Subsingleton.elim i j, Knot.trefoilFamily_injective hu h⟩), rfl⟩
  · funext i
    simp only [zero_div, sub_zero]
    rfl

/-- Non-example. No family of knots ends with the curve for `u = 1`, which passes twice through the
origin. -/
theorem not_exists_linkFamily_trefoil :
    ¬ ∃ L : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t i, L.toFun t i = Knot.trefoilFamily (2 - t) := by
  rintro ⟨L, hL⟩
  obtain ⟨K, hK⟩ := L.exists_link' 1 ⟨zero_le_one, le_rfl⟩
  refine Knot.trefoilFamily_one_not_injective fun s t h => ?_
  have h1 : ∀ s, K 0 s = Knot.trefoilFamily 1 s := fun s => by
    rw [hK, hL]
    norm_num
  exact (K.injective' 0 0 s t (by rw [← h1, ← h1] at h; exact h)).2

/-! ### The projection to the plane -/

/-- Property. The projection of a family of links has no triple points at a time exactly when the
link at this time has none. -/
theorem hasNoTriplePoint_shadow_iff {n : ℕ}
    (L : LinkFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (t : ℝ)
    (hK : L.toFun t = K) :
    (L.shadow (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) finrank_euclideanSpace_fin
      Diagram.contDiff_vertProj.contMDiff fun _ _ _ _ =>
        BoundarylessManifold.isInteriorPoint).HasNoTriplePoint t ↔ HasNoTriplePoint K := by
  have hinj : ∀ x y : Σ _ : Fin n, Set.Ico 0 (2 * Real.pi), K x.1 x.2 = K y.1 y.2 → x = y := by
    rintro ⟨i, s, hs⟩ ⟨j, s', hs'⟩ h
    obtain ⟨rfl, k, hk⟩ := K.injective h
    have h1 : k < 1 := by
      have : (k : ℝ) < 1 := by nlinarith [hs.2, hs'.1, Real.two_pi_pos]
      exact_mod_cast this
    have h2 : -1 < k := by
      have : (-1 : ℝ) < k := by nlinarith [hs.1, hs'.2, Real.two_pi_pos]
      exact_mod_cast this
    obtain rfl : k = 0 := by omega
    obtain rfl : s = s' := by simpa [sub_eq_zero] using hk
    rfl
  have hsurj : ∀ p ∈ K.carrier, ∃ x : Σ _ : Fin n, Set.Ico 0 (2 * Real.pi), K x.1 x.2 = p := by
    intro p hp
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hp
    obtain ⟨s', hs', h⟩ := (K.periodic i).exists_mem_Ico₀ Real.two_pi_pos s
    exact ⟨⟨i, s', hs'⟩, h.symm⟩
  have hpos : ∀ x : Σ _ : Fin n, Set.Ico 0 (2 * Real.pi),
      Diagram.vertProj (L.toFun t x.1 x.2) = Diagram.vertProj (K x.1 x.2) := fun x => by rw [hK]
  constructor
  · intro h q
    by_contra hq
    rw [not_le] at hq
    obtain ⟨u, hu, hcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hq)
    obtain ⟨_, _, _, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 hcard
    obtain ⟨hx, hxq⟩ := hu (Set.mem_insert _ _)
    obtain ⟨hy, hyq⟩ := hu (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨hz, hzq⟩ := hu (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    obtain ⟨x, rfl⟩ := hsurj _ hx
    obtain ⟨y, rfl⟩ := hsurj _ hy
    obtain ⟨z, rfl⟩ := hsurj _ hz
    rcases h x y z ((hpos x).trans ((hxq.trans hyq.symm).trans (hpos y).symm))
      ((hpos y).trans ((hyq.trans hzq.symm).trans (hpos z).symm)) with rfl | rfl | rfl
    exacts [hxy rfl, hyz rfl, hxz rfl]
  · intro h x y z hxy hyz
    by_contra hne
    push Not at hne
    have hxy' := (hpos x).symm.trans (hxy.trans (hpos y))
    have hyz' := (hpos y).symm.trans (hyz.trans (hpos z))
    have hmem : ∀ x : Σ _ : Fin n, Set.Ico 0 (2 * Real.pi), K x.1 x.2 ∈ K.carrier := fun x =>
      Set.mem_iUnion.2 ⟨x.1, x.2, rfl⟩
    have hsub : ({K x.1 x.2, K y.1 y.2, K z.1 z.2} : Set _) ⊆
        {p ∈ K.carrier | Diagram.vertProj p = Diagram.vertProj (K y.1 y.2)} := by
      rintro p (rfl | rfl | rfl)
      exacts [⟨hmem x, hxy'⟩, ⟨hmem y, rfl⟩, ⟨hmem z, hyz'.symm⟩]
    have h3 := (Set.encard_le_encard hsub).trans (h _)
    rw [Set.encard_eq_three.2 ⟨_, _, _, fun h => hne.1 (hinj x y h),
      fun h => hne.2.2 (hinj x z h), fun h => hne.2.1 (hinj y z h), rfl⟩] at h3
    exact absurd h3 (by decide)

end Published3.LinkFamilySanity
