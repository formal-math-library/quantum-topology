/-
A short filling family of curves on every marked surface, with computable bounds.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Curves
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Meetings
import Canon.Surface.ConjugacyProblem.Proofs.Model.Transport
import Mathlib.Computability.Primrec.Basic

/-!
# Bounds for one family of curves

Every marked surface of genus `G` has at most `6 G` curves of bounded length such that the length
of each curve and the sum of its crossings with them bound each other linearly and two short
curves cross little, all bounds being a polynomial in the genus and the length.

## Main definitions

* `NormalSurfaces.Conjugacy.lengthBound`: the shape of the bounds.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.exists_family_bounds`: the family and its bounds.
-/

noncomputable section

open Set Function Topology Surface Canon
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- The shape of the bounds in genus `G` at the length `N`. -/
def lengthBound (K G N : ℕ) : ℕ :=
  K * ((G + 1) ^ 7 * (N + 1) ^ 2)

/-- A polynomial of smaller degrees with a smaller coefficient is within the bound. -/
theorem le_lengthBound {K G N x c i j : ℕ} (h : x ≤ c * ((G + 1) ^ i * (N + 1) ^ j))
    (hc : c ≤ K) (hi : i ≤ 7) (hj : j ≤ 2) : x ≤ lengthBound K G N :=
  h.trans (Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hi)
    (Nat.pow_le_pow_right (by omega) hj)))

/-- The bounds are computable. -/
theorem computable_lengthBound (K : ℕ) : Computable₂ (lengthBound K) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hG : Primrec fun q : ℕ × ℕ => (q.1 + 1) ^ 7 :=
    hpow.comp (Primrec.succ.comp Primrec.fst) (Primrec.const 7)
  have hN : Primrec fun q : ℕ × ℕ => (q.2 + 1) ^ 2 :=
    hpow.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 2)
  exact (Primrec.nat_mul.comp (Primrec.const K) (Primrec.nat_mul.comp hG hN)).to_comp.to₂

namespace MarkedSurface

variable {G : ℕ} (M : MarkedSurface G)

/-- A class has a carrier which meets the union of a minimal family at most the sum of its
crossing numbers with the classes of the family. -/
theorem exists_carrier_meetings {ι : Type} [Fintype ι]
    {d : ι → SimpleClosedCurve (𝓡 2) M.carrier} (hd : SimpleClosedCurve.IsMinimalFamily d)
    {x : ι → M.Curve} (hx : ∀ j, M.Carries (d j) (x j).1) (c : M.Curve) :
    ∃ b, M.Carries b c.1 ∧
      (b.range ∩ ⋃ j, (d j).range).encard ≤ ((∑ j, M.inter (x j) c : ℕ) : ℕ∞) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ, hγ⟩ := c.2
  obtain ⟨b, hbd, hbγ, hmin⟩ := exists_homotopic_isMinimalWith o hd hγ.not_null
  have hb := hγ.of_isHomotopicTo hbγ
  refine ⟨b, hb, ?_⟩
  have hfin : ∀ j, (b.range ∩ (d j).range).Finite := fun j =>
    finite_inter_range o (hbd.transverse j)
  rw [inter_iUnion, ← (finite_iUnion hfin).cast_ncard_eq, Nat.cast_le]
  calc (⋃ j, b.range ∩ (d j).range).ncard
      = (⋃ j ∈ (Finset.univ : Finset ι), b.range ∩ (d j).range).ncard := by simp
    _ ≤ ∑ j, (b.range ∩ (d j).range).ncard := Finset.set_ncard_biUnion_le _ _
    _ = ∑ j, M.inter (x j) c := Finset.sum_congr rfl fun j _ => by
      rw [M.inter_comm, inter_eq_ncard hb (hx j) (hbd.transverse j) (hmin j).1]

/-- The family and its bounds, in the form of the laws of twists. -/
def IsBoundedFamily (b : ℕ → ℕ) (F₀ : Finset M.Curve) : Prop :=
  (∀ N, ∀ x ∈ F₀, classLength x.1 ≤ b N) ∧
    (∀ N (c : M.Curve), classLength c.1 ≤ b N * (M.curveData F₀).weight F₀ c) ∧
    (∀ N (c : M.Curve), (M.curveData F₀).weight F₀ c ≤ b N * classLength c.1) ∧
    ∀ {N} (c x : M.Curve), classLength c.1 ≤ N → classLength x.1 ≤ N → M.inter c x ≤ b N

/-- A bounded family on one marked surface gives one on every other of the same genus. -/
theorem exists_isBoundedFamily_of_same_genus (M' : MarkedSurface G) {b : ℕ → ℕ}
    {F₀ : Finset M'.Curve} (h : M'.IsBoundedFamily b F₀) :
    ∃ F : Finset M.Curve, F.card ≤ F₀.card ∧ M.IsBoundedFamily b F := by
  obtain ⟨hlen, hfill, hwt, hinter⟩ := h
  let f : M'.Curve → M.Curve := fun c => ⟨c.1, M'.exists_carries_of_curve M c⟩
  let f' : M.Curve → M'.Curve := fun c => ⟨c.1, M.exists_carries_of_curve M' c⟩
  have hw : ∀ c, (M.curveData (F₀.image f)).weight (F₀.image f) c =
      (M'.curveData F₀).weight F₀ (f' c) := fun c => by
    show ∑ x ∈ F₀.image f, M.inter x c = ∑ x ∈ F₀, M'.inter x (f' c)
    rw [Finset.sum_image fun x _ y _ (hxy : f x = f y) => Subtype.ext (congrArg Subtype.val hxy :)]
    exact Finset.sum_congr rfl fun x _ => (M.inter_congr M' (c := f x) rfl rfl).symm
  refine ⟨F₀.image f, Finset.card_image_le, fun N x hx => ?_, fun N c => ?_, fun N c => ?_,
    fun c x hc hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hlen N y hy
  · rw [hw]; exact hfill N (f' c)
  · rw [hw]; exact hwt N (f' c)
  · rw [← M.inter_congr M' (c := c) (d := x) (c' := f' c) (d' := f' x) rfl rfl]
    exact hinter (f' c) (f' x) hc hx

end MarkedSurface

variable {X E : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [T2Space X] [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → X} {n : ℕ}

/-- The bound on lengths from meetings, in the shape of the bounds. -/
theorem fill_arith {m n K₁ w : ℕ} (hpos : 0 < n * m * w) :
    (4 * m + 1) * (K₁ * (n * m * w + 2) + 2 * m) ≤
      5 * n * (3 * K₁ + 2) * (m + 1 + 1) ^ 3 * w := by
  have hstep : K₁ * (n * m * w + 2) + 2 * m ≤ (3 * K₁ + 2) * ((m + 1 + 1) * (n * m * w)) := by
    generalize n * m * w = B at hpos
    have h1 : B ≤ (m + 1 + 1) * B := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : m ≤ (m + 1 + 1) * B :=
      (show m ≤ m + 1 + 1 by omega).trans (Nat.le_mul_of_pos_right _ hpos)
    nlinarith
  calc (4 * m + 1) * (K₁ * (n * m * w + 2) + 2 * m)
      ≤ 5 * (m + 1 + 1) * ((3 * K₁ + 2) * ((m + 1 + 1) * (n * m * w))) :=
        Nat.mul_le_mul (by omega) hstep
    _ ≤ 5 * (m + 1 + 1) * ((3 * K₁ + 2) * ((m + 1 + 1) * (n * (m + 1 + 1) * w))) := by
        gcongr
        omega
    _ = _ := by ring

/-- The bound on weights, in the shape of the bounds. -/
theorem weight_arith (m n T : ℕ) :
    n * m * ((2 * m + 1) * (T * (2 * m))) ≤
      6 * n * T * (m + 1 + 1) ^ 3 := by
  calc n * m * ((2 * m + 1) * (T * (2 * m)))
      ≤ n * (m + 1 + 1) * (3 * (m + 1 + 1) * (T * (2 * (m + 1 + 1)))) := by
        gcongr <;> omega
    _ = _ := by ring

/-- The bound on crossings, in the shape of the bounds. -/
theorem inter_arith (m n T N : ℕ) :
    (2 * m + 1) * N * (T * (n * m * (n * m * ((2 * m + 1) * (T * (2 * m))) * N))) ≤
      18 * n ^ 2 * T ^ 2 * ((m + 1 + 1) ^ 5 * (N + 1) ^ 2) := by
  calc (2 * m + 1) * N * (T * (n * m * (n * m * ((2 * m + 1) * (T * (2 * m))) * N)))
      ≤ 3 * (m + 1 + 1) * (N + 1) * (T * (n * (m + 1 + 1) * (n * (m + 1 + 1) *
          (3 * (m + 1 + 1) * (T * (2 * (m + 1 + 1)))) * (N + 1)))) := by
        gcongr <;> omega
    _ = _ := by ring

/-- The bounds on a marked surface with an adapted covering. -/
theorem exists_bounds_of_adaptedCover [NeZero n] (N : Necklace X n) (hp : IsCoveringMap p)
    (hps : Surjective p) (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p) :
    ∃ K : ℕ, ∀ {m : ℕ} {M : MarkedSurface (m + 1)}, AdaptedCover p ψ M →
      ∃ F₀ : Finset M.Curve, F₀.card ≤ n * (m + 1) ∧
        M.IsBoundedFamily (lengthBound K (m + 1)) F₀ := by
  classical
  obtain ⟨L, g, hLp, hLg⟩ := exists_bandLifts N hp hps
  choose ℓ hℓ using fun i => exists_hasLengthLE (ψ.symm (g i))
  set K₀ := Finset.univ.sup ℓ
  obtain ⟨T, hT⟩ := exists_inter_le_meetings N hp hps ψ
  obtain ⟨K₁, hK₁⟩ := exists_classLength_le_meetings N hp hps ψ
  set K := 5 * (K₀ + 2) + 5 * n * (3 * K₁ + 2) + 6 * n * T + 18 * n ^ 2 * T ^ 2
  refine ⟨K, fun {m M} A => ?_⟩
  have hm : 0 < m := by have := M.two_le; omega
  obtain ⟨ι, _, e, he, hcard, hfam, hgraph, hlen, hpar⟩ := exists_coverCurves N A hm hp hLp hLg
    (K₀ := K₀) fun i => (hℓ i).mono (Finset.le_sup (Finset.mem_univ i))
  choose x hx1 hxrep hxlen using hlen
  let xc : ι → M.Curve := fun j => ⟨elementClass (x j), _, x j, hx1 j, rfl, hxrep j⟩
  set F₀ := (Finset.univ : Finset ι).image xc with hF₀
  have hsum : ∀ c : M.Curve,
      ∑ j, M.inter (xc j) c ≤ n * m * (M.curveData F₀).weight F₀ c := fun c => by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => Finset.single_le_sum
      (f := fun y => M.inter y c) (fun y _ => Nat.zero_le _)
      (Finset.mem_image_of_mem xc (Finset.mem_univ j))).trans ?_
    rw [Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hmeet : ∀ c : M.Curve, ∃ b, M.Carries b c.1 ∧ (b.range ∩ A.proj ⁻¹' N.graph).encard ≤
      ((n * m * (M.curveData F₀).weight F₀ c : ℕ) : ℕ∞) := fun c => by
    obtain ⟨b, hb, hb'⟩ := M.exists_carrier_meetings hfam (x := xc)
      (fun j => ⟨x j, hx1 j, rfl, hxrep j⟩) c
    exact ⟨b, hb, hgraph ▸ hb'.trans (Nat.cast_le.2 (hsum c))⟩
  have hcross : ∀ (c : M.Curve) (y : M.Curve), y ∈ F₀ →
      M.inter y c ≤ (2 * m + 1) * classLength c.1 * (T * (2 * m)) := fun c y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    rw [M.inter_comm]
    refine hT A ((he j).parallel 1) c (xc j) (2 * m) ?_ (hpar j)
    exact MarkedSurface.Carries.of_isHomotopicTo (γ := (he j).parallel 0)
      ⟨x j, hx1 j, rfl, hxrep j⟩ ⟨1, .inl rfl, fun u => e j (u.2, 1 - u.1),
        (he j).contMDiff.continuous.comp (by fun_prop),
        fun t => by simp [IsAnnularBand.parallel], fun t => by simp [IsAnnularBand.parallel],
        fun u t => (he j).periodic t _⟩
  have hwt : ∀ c : M.Curve, (M.curveData F₀).weight F₀ c ≤
      n * m * ((2 * m + 1) * (T * (2 * m))) * classLength c.1 := fun c => by
    refine (Finset.sum_le_card_nsmul _ _ _ (hcross c)).trans ?_
    rw [smul_eq_mul]
    calc F₀.card * ((2 * m + 1) * classLength c.1 * (T * (2 * m)))
        ≤ n * m * ((2 * m + 1) * classLength c.1 * (T * (2 * m))) :=
          Nat.mul_le_mul_right _ (Finset.card_image_le.trans hcard)
      _ = _ := by ring
  refine ⟨F₀, (Finset.card_image_le.trans hcard).trans (Nat.mul_le_mul_left _ (by omega)),
    fun N' y hy => ?_, fun N' c => ?_, fun N' c => ?_, fun {N'} c y hc hy => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    refine le_lengthBound (c := 5 * (K₀ + 2)) (i := 2) (j := 0) ((hxlen j).trans ?_)
      (by omega) (by omega) (by omega)
    calc (4 * m + 1) * (m * K₀ + 2 * m) ≤ 5 * (m + 1 + 1) * ((m + 1 + 1) * (K₀ + 2)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = _ := by ring
  · obtain ⟨b, hb, hb'⟩ := hmeet c
    obtain ⟨hpos, hlen'⟩ := hK₁ A b c _ hb hb'
    exact (hlen'.trans (fill_arith hpos)).trans (Nat.mul_le_mul_right _
      (le_lengthBound (c := 5 * n * (3 * K₁ + 2)) (i := 3) (j := 0) (by simp) (by omega)
        (by omega) (by omega)))
  · exact (hwt c).trans (Nat.mul_le_mul_right _ (le_lengthBound (c := 6 * n * T) (i := 3)
      (j := 0) (by simpa using weight_arith m n T) (by omega) (by omega) (by omega)))
  · obtain ⟨b, hb, hb'⟩ := hmeet y
    refine le_lengthBound (c := 18 * n ^ 2 * T ^ 2) (i := 5) (j := 2)
      ((hT A b c y _ hb hb').trans (le_trans ?_ (inter_arith m n T N')))
      (by omega) (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((hwt y).trans (Nat.mul_le_mul_left _ hy))))

namespace MarkedSurface

/-- **The family of curves.**  With one computable bound, every marked surface of genus `G` has at
most `6 G` curves of bounded length which bound lengths by crossings and crossings by lengths. -/
theorem exists_family_bounds :
    ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∀ {G : ℕ} (M : MarkedSurface G),
      ∃ F₀ : Finset M.Curve, F₀.card ≤ 6 * G ∧ M.IsBoundedFamily (g G) F₀ := by
  obtain ⟨E, _, _, _, p, hp, hps, ⟨N⟩, ⟨φ⟩⟩ := exists_genusTwo_necklace
  obtain ⟨K, hK⟩ := exists_bounds_of_adaptedCover N hp hps φ.symm
  refine ⟨lengthBound K, computable_lengthBound K, fun {G} M => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, G = m + 1 := ⟨G - 1, by have := M.two_le; omega⟩
  obtain ⟨b, e, ⟨A⟩⟩ := exists_adaptedCover (StandardCollar.orientation 2) hp hps φ.symm M
  obtain ⟨F₀, hcard, hF₀⟩ := hK A
  obtain ⟨F, hF, hFb⟩ := M.exists_isBoundedFamily_of_same_genus _ hF₀
  exact ⟨F, hF.trans hcard, hFb⟩

end MarkedSurface

end NormalSurfaces.Conjugacy

end
