/-
Tests of the closure of a string link without isotopy.
-/
import Canon.Lemmas.Aarhus.StraightStrand
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Tangle.Closure.CoplanarLinking
import Canon.Lemmas.Tangle.Isotopy
import Canon.Published2.StringLinkClosure

/-!
# Tests of the closure of a string link

* `isClosure_straightStrand`: a straight strand and an arc outside the box form a closure.
* `lt_add_two_pi`: the part of a component along the strand is shorter than a period.
* `closesTo_iff`: up to isotopy of the string link and of the link, the closures are those of
  `TangleB.ClosesTo`.
* `exists_eq_toSpace`: every point of a strand lies on the component with its number.
* `not_isClosure_of_width_ne_one`: a tangle in a box of width other than one has no closure.
* `not_isClosure_hopfLink`: straight strands in the plane `y = 0` do not have the Hopf link as a
  closure.
-/

namespace Published2.StringLinkClosureSanity

open Set StringLinkClosure
open scoped Manifold

/-- The straight strand in the unit box, together with an arc outside the box, forms a closure: the
knot `Aarhus.StraightClosure.knot 1`. -/
theorem isClosure_straightStrand :
    IsClosure (fun _ => 1 / 2) Aarhus.straightStrand (Aarhus.StraightClosure.knot 1) := by
  refine ⟨⟨rfl, fun i => ?_⟩, fun i => ⟨fun s => Real.arctan ((2 * s - 1) / 11),
    (Real.continuous_arctan.comp (by fun_prop)).continuousOn,
    fun x _ y _ h => Real.arctan_strictMono (by linarith), fun s hs => ?_,
    fun t ht => ⟨?_, Aarhus.StraightClosure.not_mem_box ⟨?_, ?_⟩⟩⟩⟩
  · constructor <;> rw [Aarhus.straightStrand_arc] <;> simp [Aarhus.straightStrand]
  · have hv : |(2 * s - 1) / 11| ≤ 1 / 11 := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    change Aarhus.StraightClosure.curve 1 _ = _
    rw [Aarhus.StraightClosure.curve_one_arctan hv, Aarhus.straightStrand_arc, TangleB.toSpace]
    congr 3
    ring_nf
  · change Aarhus.StraightClosure.curve 1 t 1 = 0
    simp [Aarhus.StraightClosure.curve]
  · convert ht.1 using 1
    norm_num
  · convert ht.2 using 1
    rw [add_comm]
    norm_num

/-- A tangle related to a string link by a fixed-end isotopy is a string link over the same points,
if its strands are numbered in the same way. -/
theorem isStringLink_of_fixedEndIsotopic {n : ℕ} {p : Fin n → ℝ} {T T' : TangleB n 0}
    (hT : T.IsStringLink p) (h : T.FixedEndIsotopic T') (h0 : ∀ i, T'.arc i 0 = T.arc i 0) :
    T'.IsStringLink p := by
  have hw := h.width_eq
  have hh := h.height_eq
  obtain ⟨F, -, hF, ⟨σ, -, φ, -, -, -, hσ, -⟩, ⟨σ', -, φ', -, -, -, hσ', -⟩⟩ := h
  refine ⟨hw ▸ hT.1, fun i => ?_⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨-, hφ0, hφ1, hφ⟩ := hσ i
  obtain ⟨-, hφ0', hφ1', hφ'⟩ := hσ' (σ i)
  have e0 : T'.arc (σ' (σ i)) 0 = T.arc i 0 := by
    rw [hφ' 0 h00, hφ0', (hF 1 (σ i)).1, hφ 0 h00, hφ0]
  have e1 : T'.arc (σ' (σ i)) 1 = T.arc i 1 := by
    rw [hφ' 1 h11, hφ1', (hF 1 (σ i)).2, hφ 1 h11, hφ1]
  have hi : σ' (σ i) = i :=
    (T.arc_injective _ _ 0 h00 0 h00 ((h0 _).symm.trans e0)).1
  rw [hi] at e0 e1
  rw [e0, e1, ← hh]
  exact hT.2 i

/-- A map of parameters as in the definition of a closure covers less than one period, since the
strand has no double points. -/
theorem lt_add_two_pi {n : ℕ} {T : TangleB n 0} {i : Fin n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, K i (f s) = TangleB.toSpace (T.arc i s)) :
    f 1 < f 0 + 2 * Real.pi := by
  by_contra! hlt
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hf
    ⟨by linarith [Real.pi_pos], hlt⟩
  have e : TangleB.toSpace (T.arc i s) = TangleB.toSpace (T.arc i 0) := by
    rw [← h s hs, ← h 0 h0, hfs, K.periodic i]
  obtain ⟨-, rfl⟩ := T.arc_injective i i s hs 0 h0 (Prod.ext (congrArg (· 0) e)
    (Prod.ext (congrArg (· 1) e) (congrArg (· 2) e)))
  linarith [Real.pi_pos]

/-- The closures of `TangleB.ClosesTo` are the links isotopic to a closure, without isotopy, of a
string link that is isotopic to the given one. -/
theorem closesTo_iff {n : ℕ} (T : TangleB n 0)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    T.ClosesTo L ↔ ∃ (p : Fin n → ℝ) (T' : TangleB n 0)
      (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      T.IsStringLink p ∧ T.FixedEndIsotopic T' ∧ L.IsotopicB K ∧ IsClosure p T' K := by
  constructor
  · rintro ⟨⟨p, hp⟩, T', K, hT, h0, hL, hK⟩
    refine ⟨p, T', K, hp, hT, hL, isStringLink_of_fixedEndIsotopic hp hT h0, fun i => ?_⟩
    obtain ⟨f, hc, hm, -, hf⟩ := hK i
    exact ⟨f, hc, hm, hf⟩
  · rintro ⟨p, T', K, hp, hT, hL, hp', hK⟩
    refine ⟨⟨p, hp⟩, T', K, hT, fun i => ?_, hL, fun i => ?_⟩
    · rw [(hp.2 i).1, (hp'.2 i).1, hT.height_eq]
    · obtain ⟨f, hc, hm, hf⟩ := hK i
      exact ⟨f, hc, hm, lt_add_two_pi hc hf.1, hf⟩

/-- A closure of a string link without isotopy is a closure in the sense of
`TangleB.ClosesTo`. -/
theorem closesTo_of_isClosure {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : IsClosure p T K) : T.ClosesTo K :=
  (closesTo_iff T K).2 ⟨p, T, K, h.1, .refl _, .refl _, h⟩

/-- Every point of a strand lies on the component of the closure with the same number. -/
theorem exists_eq_toSpace {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : IsClosure p T K) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ t, K i t = TangleB.toSpace (T.arc i s) := by
  obtain ⟨f, -, -, hf, -⟩ := h.2 i
  exact ⟨f s, hf s hs⟩

/-- A tangle in a box of width other than one has no closure. -/
theorem not_isClosure_of_width_ne_one {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0} (h : T.width ≠ 1)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ¬ IsClosure p T K :=
  fun hK => h hK.1.1

/-- A string link on two strands in the plane `y = 0` does not have the Hopf link as a closure. -/
theorem not_isClosure_hopfLink {p : Fin 2 → ℝ} {T : TangleB 2 0}
    (hT : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (T.arc i s).2.1 = 0) : ¬ IsClosure p T Knot.hopfLink := by
  intro h
  have h0 := (closesTo_of_isClosure h).linkingNumber_eq_zero_of_coplanar hT 0 1
  rw [Knot.Link.linkingNumber_hopfLink (by decide)] at h0
  norm_num at h0

end Published2.StringLinkClosureSanity
