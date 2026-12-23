import Canon.Soergel.LinkHomology
import Canon.Lemmas.Soergel.LinkInvariance
import Canon.Lemmas.Soergel.TwoStrandUnknot
import Canon.Lemmas.Soergel.FullTwistTwo
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.TorusInduction.FamilyExpansion
import Canon.Lemmas.Soergel.TrefoilChirality
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.Braid.Torus
import Canon.TorusLinkHomology.Variables.Sanity
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.Braided

/-!
# Tests for the triply graded homology of a link

Over every commutative ring of coefficients:

* The homology of the Rouquier complex of any braid word closing to a link is a homology of the
  link, and by Khovanov's theorem every homology of the link agrees with it up to a shift; two
  homologies of one link agree up to a shift, and the notion depends on the link only up to
  isotopy and renumbering of its components.
* Every link has a homology: by Alexander's theorem it is a closure of the braid of some word.
* The homology in the normalisation of Hogancamp and Mellit is a homology of the link as well.
* Markov's moves: the homology of a braid word is a homology of the closures of every Markov
  equivalent braid. In particular the homology of the braid `X_{m,n}` of Hogancamp and Mellit is a
  homology of the `(m, n)` torus link, the closure of the torus braid on `m` strands.
* The unknot: its homology is, up to a shift, that of the polynomial ring in one variable, of rank
  one in the tridegrees `(2 d, 0, 0)` and `(2 d - 2, 1, 0)` for `d ≥ 0` and zero elsewhere.
* The right-handed trefoil: its homology is three shifted copies of that of the unknot.

Over the rational numbers:

* The zero family and the homology of the full twist on two strands are not homologies of the
  unknot, and the homologies of the unknot and of the left-handed trefoil are not homologies of the
  right-handed trefoil.
* The `(2, 2)` torus link: every homology of a closure of the torus braid on two strands with two
  twists has, up to a shift, the dimensions given by the rational function `f_00` of Elias and
  Hogancamp.
-/

namespace Soergel

open scoped Manifold

variable {k : Type} [CommRing k] {m : ℕ}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {H H' : ℤ → ℤ → ℤ → Type} [∀ i j l, AddCommGroup (H i j l)] [∀ i j l, Module k (H i j l)]
  [∀ i j l, AddCommGroup (H' i j l)] [∀ i j l, Module k (H' i j l)]

/-- The triply graded homology of the Rouquier complex of a braid word is a triply graded homology
of every link that the braid closes to. -/
theorem isLinkHomology_HHH_rouquierEH {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    IsLinkHomology k L (HHH (rouquierEH k n w)) := by
  refine ⟨n, w, 0, 0, 0, hL, fun i j l => ?_⟩
  rw [add_zero, add_zero, add_zero]
  exact ⟨LinearEquiv.refl k _⟩

/-- The triply graded homology of the Rouquier complex of a braid word in the normalisation of
Hogancamp and Mellit, which is that of Elias and Hogancamp shifted by the exponent sum of the
word, is a triply graded homology of every link that the braid closes to. -/
theorem isLinkHomology_HHH_rouquierHM {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    IsLinkHomology k L (HHH (rouquierHM k n w)) := by
  refine ⟨n, w, -(w.map fun x => if x.2 then (1 : ℤ) else -1).sum, 0,
    (w.map fun x => if x.2 then (1 : ℤ) else -1).sum, hL, fun i j l => ?_⟩
  obtain ⟨f⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k n w
    (i + -(w.map fun x => if x.2 then (1 : ℤ) else -1).sum) j
    (l + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum)
  rw [neg_add_cancel_right, add_sub_cancel_right] at f
  rw [add_zero]
  exact ⟨f.symm⟩

/-- **Every oriented link has a triply graded homology**, over every commutative ring of
coefficients: by Alexander's theorem the link is a closure of the braid of some word, and the
homology of the Rouquier complex of the word is a homology of the link. -/
theorem exists_isLinkHomology_HHH_rouquierEH (k : Type) [CommRing k]
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), IsLinkHomology k L (HHH (rouquierEH k n w)) := by
  obtain ⟨L₁, hL, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  obtain ⟨w, C, -, hC, hiso⟩ := hβ.of_isotopic hL.symm
  exact ⟨n, w, isLinkHomology_HHH_rouquierEH w ⟨w, C, rfl, hC, hiso⟩⟩

/-- **Khovanov's theorem**: a triply graded homology of a link agrees, up to a shift of the three
gradings, with the homology of the Rouquier complex of every braid word whose braid closes to the
link. -/
theorem IsLinkHomology.exists_shift_linearEquiv_HHH (h : IsLinkHomology k L H) {n : ℕ}
    (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (H i j l ≃ₗ[k] HHH (rouquierEH k n w) (i + a) (j + b) (l + c)) := by
  obtain ⟨n₀, w₀, a₀, b₀, c₀, hL₀, e₀⟩ := h
  obtain ⟨a, b, c, e⟩ := exists_shift_HHH_of_isClosure k w₀ w hL₀ hL
  refine ⟨a₀ + a, b₀ + b, c₀ + c, fun i j l => ?_⟩
  obtain ⟨f⟩ := e₀ i j l
  obtain ⟨g⟩ := e (i + a₀) (j + b₀) (l + c₀)
  rw [add_assoc i, add_assoc j, add_assoc l] at g
  exact ⟨f.trans g⟩

/-- Two triply graded homologies of one link agree up to a shift of the three gradings. -/
theorem IsLinkHomology.exists_shift_linearEquiv (h : IsLinkHomology k L H)
    (h' : IsLinkHomology k L H') :
    ∃ a b c : ℤ, ∀ i j l : ℤ, Nonempty (H i j l ≃ₗ[k] H' (i + a) (j + b) (l + c)) := by
  obtain ⟨n, w, a', b', c', hL, e'⟩ := h'
  obtain ⟨a, b, c, e⟩ := h.exists_shift_linearEquiv_HHH w hL
  refine ⟨a - a', b - b', c - c', fun i j l => ?_⟩
  obtain ⟨f⟩ := e i j l
  obtain ⟨g⟩ := e' (i + (a - a')) (j + (b - b')) (l + (c - c'))
  rw [show i + (a - a') + a' = i + a by ring, show j + (b - b') + b' = j + b by ring,
    show l + (c - c') + c' = l + c by ring] at g
  exact ⟨f.trans g.symm⟩

/-- A family isomorphic, tridegree by tridegree, to a shift of a triply graded homology of a link
is a triply graded homology of the link. -/
theorem IsLinkHomology.of_shift_linearEquiv (h : IsLinkHomology k L H) (a b c : ℤ)
    (e : ∀ i j l : ℤ, Nonempty (H' i j l ≃ₗ[k] H (i + a) (j + b) (l + c))) :
    IsLinkHomology k L H' := by
  obtain ⟨n, w, a', b', c', hL, e'⟩ := h
  refine ⟨n, w, a + a', b + b', c + c', hL, fun i j l => ?_⟩
  obtain ⟨f⟩ := e i j l
  obtain ⟨g⟩ := e' (i + a) (j + b) (l + c)
  rw [add_assoc i, add_assoc j, add_assoc l] at g
  exact ⟨f.trans g⟩

/-- The triply graded homology is an invariant of oriented links: a homology of a link is a
homology of every link obtained from it by an isotopy and a renumbering of the components. -/
theorem IsLinkHomology.of_equivalent (h : IsLinkHomology k L H) (hLL' : L.Equivalent L') :
    IsLinkHomology k L' H := by
  obtain ⟨n, w, a, b, c, hL, e⟩ := h
  exact ⟨n, w, a, b, c, hL.of_equivalent hLL', e⟩

/-- **Markov's moves.** The triply graded homology of the Rouquier complex of a braid word is a
triply graded homology of every link that is a closure of a Markov equivalent braid: of a
conjugate braid, and of the braid with one more strand and one more crossing, positive or
negative, between the last two strands. -/
theorem isLinkHomology_HHH_rouquierEH_of_markovEquiv {n n' : ℕ} (w : List (Fin (n - 1) × Bool))
    {β : Braid.BraidGroup n'}
    (h : Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩ ⟨n', β⟩)
    (hL : Braid.IsClosure β L) : IsLinkHomology k L (HHH (rouquierEH k n w)) :=
  isLinkHomology_HHH_rouquierEH w (h.isClosure_iff.2 hL)

/-- **The torus link `T(p, q)`** (Hogancamp–Mellit, (1.1)). For `p ≥ 1` the triply graded
homology, in the normalisation of Hogancamp and Mellit, of any braid word of `X_{p,q}` on `p + q`
strands is a triply graded homology of every link that is a closure of the torus braid
`(σ_1 ⋯ σ_{p-1})^q` on `p` strands. -/
theorem isLinkHomology_HHH_rouquierHM_blockCrossing {p q : ℕ} (hp : 1 ≤ p)
    (w : List (Fin (p + q - 1) × Bool))
    (hw : Braid.BraidGroup.mk (p + q) (FreeGroup.mk w) = Braid.blockCrossing p q)
    (hL : Braid.IsClosure (Braid.torusBraid p q) L) :
    IsLinkHomology k L (HHH (rouquierHM k (p + q) w)) :=
  isLinkHomology_HHH_rouquierHM w
    (hw ▸ (Braid.markovEquiv_blockCrossing_torusBraid hp q).isClosure_iff.2 hL)

/-! ### The unknot -/

/-- The unknot is the closure of the empty braid word on one strand. -/
private theorem isClosure_nil_unknot :
    Braid.IsClosure (Braid.BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))))
      Knot.unknot :=
  Braid.ClosedBraid.isClosure_of_isClosedBraid Braid.ClosedBraid.isClosedBraid_nil_unknot

/-- The triply graded homology of the polynomial ring in one variable is a triply graded homology
of the unknot. -/
theorem isLinkHomology_unknot_HHH_regular (k : Type) [CommRing k] :
    IsLinkHomology k Knot.unknot (HHH (regular k 1)) :=
  isLinkHomology_HHH_rouquierEH [] isClosure_nil_unknot

/-- The triply graded homology of the unknot: up to a shift it has rank one in the tridegrees
`(2 d, 0, 0)` and `(2 d - 2, 1, 0)` for `d ≥ 0`, and it vanishes in the others: Poincaré series
`(1 + A Q⁻²) / (1 - Q²)`. -/
theorem IsLinkHomology.finrank_unknot [Nontrivial k] (h : IsLinkHomology k Knot.unknot H) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Module.finrank k (H i j l) =
        if l + c = 0 ∧ (j + b = 0 ∨ j + b = 1) ∧ 0 ≤ i + a + 2 * (j + b) ∧ Even (i + a) then 1
        else 0 := by
  obtain ⟨a, b, c, e⟩ := h.exists_shift_linearEquiv_HHH [] isClosure_nil_unknot
  refine ⟨a, b, c, fun i j l => ?_⟩
  obtain ⟨f⟩ := e i j l
  rw [f.finrank_eq]
  exact TwoStrand.finrank_HHH_regular_one_eq k (i + a) (j + b) (l + c)

/-- The zero family is not a triply graded homology of the unknot. -/
theorem not_isLinkHomology_unknot_punit :
    ¬ IsLinkHomology ℚ Knot.unknot (fun _ _ _ : ℤ => PUnit.{1}) := by
  intro h
  obtain ⟨a, b, c, e⟩ := h.finrank_unknot
  have h0 := e (-a) (-b) (-c)
  rw [if_pos ⟨by ring, Or.inl (by ring), by simp, by simp⟩] at h0
  rw [Module.finrank_zero_of_subsingleton] at h0
  exact absurd h0 (by norm_num)

/-- The triply graded homology of the full twist on two strands, whose closure is the Hopf link,
is not a triply graded homology of the unknot: it has rank two in the tridegree `(4, 0, 0)`. -/
theorem not_isLinkHomology_unknot_HHH_fullTwist :
    ¬ IsLinkHomology ℚ Knot.unknot
      (HHH (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)])) := by
  intro h
  obtain ⟨a, b, c, e⟩ := h.finrank_unknot
  have hw : Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]) =
        Braid.garside 2 ^ 2 := rfl
  have h0 := e 4 0 0
  rw [FullTwistTwo.finrank_HHH_rouquierEH ℚ _ hw, if_neg (by norm_num), if_pos rfl,
    HHH.finrank_regular_eq, Crossing.finrank_HHH_negativeHM] at h0
  norm_num at h0
  split_ifs at h0
  omega

/-! ### The trefoil -/

/-- The right-handed trefoil is the closure of the braid word `σ_1³` on two strands. -/
private theorem isClosure_cube_rightTrefoil :
    Braid.IsClosure (Braid.BraidGroup.mk 2 (FreeGroup.mk
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]))
      Knot.rightTrefoil := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  rw [h1, map_pow, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_rightTrefoil

/-- The triply graded homology of the right-handed trefoil: up to a shift, its rank in every
tridegree is that of three shifted copies of the homology of the unknot, with Poincaré series
`(1 + Q⁴T⁻² + AT⁻²) (1 + AQ⁻²) / (1 - Q²)`. In the variables `q = Q²`, `t = T²Q⁻²`, `a = AQ⁻²`
the first factor is `q + t + a` up to a shift, the reduced superpolynomial of the `(2, 3)` torus
knot in Example A.1 of Elias and Hogancamp. -/
theorem IsLinkHomology.finrank_rightTrefoil [Nontrivial k]
    (h : IsLinkHomology k Knot.rightTrefoil H) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Module.finrank k (H i j l) =
        Module.finrank k (HHH (regular k 1) (i + a) (j + b) (l + c)) +
          Module.finrank k (HHH (regular k 1) (i + a - 4) (j + b) (l + c + 2)) +
          Module.finrank k (HHH (regular k 1) (i + a) (j + b - 1) (l + c + 2)) := by
  obtain ⟨a, b, c, e⟩ := h.exists_shift_linearEquiv
    (isLinkHomology_HHH_rouquierHM _ isClosure_cube_rightTrefoil)
  refine ⟨a, b, c, fun i j l => ?_⟩
  obtain ⟨f⟩ := e i j l
  rw [f.finrank_eq]
  exact TwoStrand.finrank_HHH_rouquierHM_trefoil k (i + a) (j + b) (l + c)

/-- The homology of the unknot is not a triply graded homology of the trefoil: the homology of
the trefoil is not zero in two homological degrees. -/
theorem not_isLinkHomology_rightTrefoil_HHH_regular :
    ¬ IsLinkHomology ℚ Knot.rightTrefoil (HHH (regular ℚ 1)) := by
  intro h
  obtain ⟨a, b, c, e⟩ := h.finrank_rightTrefoil
  have h1 := e (-a) (-b) (-c)
  have h2 := e (-a + 4) (-b) (-c - 2)
  simp only [TwoStrand.finrank_HHH_regular_one_eq] at h1 h2
  norm_num at h1 h2
  split_ifs at h1 h2 <;> omega

/-- The homology tells the right-handed trefoil from its mirror image: that of the closure of
`σ_1⁻³`, the left-handed trefoil, is not one of the right-handed trefoil. -/
theorem not_isLinkHomology_rightTrefoil_HHH_leftTrefoil :
    ¬ IsLinkHomology ℚ Knot.rightTrefoil
      (HHH (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), false), (0, false), (0, false)])) := fun h =>
  not_exists_shift_HHH_trefoil (h.exists_shift_linearEquiv_HHH _ isClosure_cube_rightTrefoil)

/-! ### The torus link on two strands -/

/-- **The `(2, 2)` torus link** (Theorem 1.6 of Elias and Hogancamp on two strands, in terms of
the link): every triply graded homology over `ℚ` of a link that is a closure of the torus braid
on two strands with two twists has, up to a shift of the three gradings, in the tridegree
`Q ^ i * A ^ j * T ^ l` the dimension given by the coefficient of that monomial in the expansion
of the rational function `f_00(q, a, t)` for `q = Q²`, `a = Q⁻²A`, `t = T²Q⁻²`. -/
theorem IsLinkHomology.finrank_torusBraid_two_two
    {H : ℤ → ℤ → ℤ → Type} [∀ i j l, AddCommGroup (H i j l)] [∀ i j l, Module ℚ (H i j l)]
    (hL : Braid.IsClosure (Braid.torusBraid 2 2) L) (h : IsLinkHomology ℚ L H) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      (Module.finrank ℚ (H i j l) : ℚ) =
        HogancampMellit.expansionCoeff (EliasHogancamp.family [false, false])
          (i + a) (j + b) (l + c) := by
  have hw : Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]) =
        Braid.garside 2 ^ 2 := rfl
  have ht : Braid.torusBraid 2 2 = Braid.garside 2 ^ 2 := Braid.torusBraid_self 2
  rw [ht, ← hw] at hL
  obtain ⟨a, b, c, e⟩ := h.exists_shift_linearEquiv_HHH _ hL
  refine ⟨a, b, c, fun i j l => ?_⟩
  obtain ⟨f⟩ := e i j l
  rw [f.finrank_eq, EliasHogancamp.expansionCoeff_family,
    EliasHogancamp.VariablesTests.series_false_false,
    ← ((EliasHogancamp.VariablesTests.finrank_HHH_rouquierEH_fullTwist_two _ hw).1
      (i + a) (j + b) (l + c)).2, Int.cast_natCast]

end Soergel
