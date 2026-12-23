/-
The limit of the traces of a banded link in a surface times the circle from the region integral.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.Asymptotics
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.CombinationLimit
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.Loops
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.Model
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.Spanning
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.TraceSheets
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.SU2Rep.SurfaceLocus
import Canon.Lemmas.WittenVolume.SU2Mass

/-!
# The Witten limit from the region integral

The banded link becomes a combination of lifts of curve systems. At the level `r` the lifts have
coloured sums of graphs as values, whose quotients by the value of the empty link tend to sums over
colourings by positive integers; at `A = -1` the same combination expresses the product of the
negated traces on the two sheets. The integral of the traces of the curves of a system, given as a
hypothesis, identifies the two.

## Main results

* `ConjectureProofs.SymplecticVolume.liouvilleMeasure_univ_pos_and_lt_top`: the volume.
* `ConjectureProofs.SymplecticVolume.tendsto_linkTrace_of_regionIntegral`: the limit.
-/

noncomputable section

open Set Filter Topology Polynomial MeasureTheory Canon SU2Rep
open scoped Manifold ContDiff LaurentPolynomial

namespace ConjectureProofs.SymplecticVolume

/-- The colourings of a graph by positive integers with steps of one at the edges. -/
abbrev UnitColourings {V E : Type} (l rt : E → V) : Type :=
  {f : V → ℕ // (∀ v, 1 ≤ f v) ∧ ∀ e, |(f (l e) : ℤ) - f (rt e)| = 1}

/-- The integral of the products of the traces of the curves of a curve system of a surface of
genus `g` is given by the colourings of its graph of regions by positive integers. -/
def HasRegionIntegrals (g : ℕ) : Prop :=
  ∀ (X : ClosedOrientedManifold 2) [ConnectedSpace X.carrier], IsSurfaceOfType g 0 X.carrier →
    ∀ (x₀ : X.carrier) [MeasurableSpace (RepSpace (FundamentalGroup X.carrier x₀))]
      [BorelSpace (RepSpace (FundamentalGroup X.carrier x₀))]
      (a b : Fin g → FundamentalGroup X.carrier x₀),
      IsStandardGenerators a b → ∀ (C : CurveSystem X.carrier) [Fintype C.regions],
      ∃ (l rt : Fin C.numCurves → C.regions) (n : Set X.carrier → ℤ)
        (η : Fin C.numCurves → FundamentalGroup X.carrier x₀),
        (∀ σ, C.IsColouring σ → ∀ i, ∀ x ∈ (l i : Set X.carrier), ∀ y ∈ (rt i : Set X.carrier),
          C.IsSideColours X.orientation σ i (σ x) (σ y) ∧ |σ x - σ y| = 1) ∧
        (∀ σ : X.carrier → ℤ,
          (∀ x ∉ C.support, ∀ y ∈ connectedComponentIn C.supportᶜ x, σ y = σ x) →
          (∀ i, ∀ x ∈ (l i : Set X.carrier), ∀ y ∈ (rt i : Set X.carrier), |σ x - σ y| = 1) →
          C.IsColouring σ) ∧
        (∀ v w, Relation.EqvGen (fun p q => ∃ i, l i = p ∧ rt i = q) v w) ∧
        (∀ V ∈ C.regions, HasEulerChar V (n V)) ∧
        (∀ V : C.regions, Even (n V + ({i | l i = V}.ncard + {i | rt i = V}.ncard : ℕ))) ∧
        (∀ i, LoopRepresents (C.curve i) (η i) ∨ LoopRepresents (C.curve i) (η i)⁻¹) ∧
        Integrable (fun x => ∏ i, RepSpace.trace (η i) x)
          (liouvilleMeasure g (FundamentalGroup X.carrier x₀)) ∧
        ∫ x, ∏ i, RepSpace.trace (η i) x ∂liouvilleMeasure g (FundamentalGroup X.carrier x₀) =
          2 / (2 * Real.pi ^ 2) ^ (g - 1) *
            ∑' f : UnitColourings l rt, ∏ V : C.regions, (f.1 V : ℝ) ^ n V

/-- The volume of the space of classes is positive and finite. -/
theorem liouvilleMeasure_univ_pos_and_lt_top {g : ℕ} {Γ : Type*} [Group Γ]
    [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (hg : 2 ≤ g) :
    (0 < liouvilleMeasure g Γ univ ∧ liouvilleMeasure g Γ univ < ⊤) ∧
      (liouvilleMeasure g Γ univ).toReal =
        2 * (∑' s : ℕ, 1 / ((s : ℝ) + 1) ^ (2 * g - 2)) / (2 * Real.pi ^ 2) ^ (g - 1) := by
  have hZ : Summable fun s : ℕ => 1 / ((s : ℝ) + 1) ^ (2 * g - 2) := by
    simpa using (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 (show 1 < 2 * g - 2 by omega))
  have hpos : 0 < ∑' s : ℕ, 1 / ((s : ℝ) + 1) ^ (2 * g - 2) :=
    hZ.tsum_pos (fun s => by positivity) 0 (by positivity)
  have heq : ∀ s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 / ((s + 1 : ℕ) : ℝ) ^ (2 * g) =
      1 / ((s : ℝ) + 1) ^ (2 * g - 2) := fun s => by
    push_cast
    rw [show 2 * g = (2 * g - 2) + 2 by omega, pow_add]
    field_simp
    simp
  rw [hab.liouvilleMeasure_univ hg, tsum_congr heq]
  refine ⟨⟨ENNReal.ofReal_pos.2 (by positivity), ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_ofReal (by positivity)⟩

/-- The root of unity of the level `r`. -/
theorem exists_levelRoot :
    ∃ A : ℕ → ℂˣ, (∀ r, (A r : ℂ) = -Complex.exp (Complex.I * Real.pi / (2 * r))) ∧
      (∀ r, 2 ≤ r → IsPrimitiveRoot (A r : ℂ) (4 * r)) ∧
      Tendsto (fun r => (A r : ℂ)) atTop (𝓝 ((-1 : ℂˣ) : ℂ)) := by
  refine ⟨fun r => Units.mk0 _ (neg_ne_zero.2
    (Complex.exp_ne_zero (Complex.I * Real.pi / (2 * r)))), fun r => rfl, fun r hr => ?_, ?_⟩
  · have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h := Complex.isPrimitiveRoot_exp_of_coprime (2 * r + 1) (4 * r) (by omega) ?_
    · change IsPrimitiveRoot (-Complex.exp _) _
      rw [show -Complex.exp (Complex.I * Real.pi / (2 * r)) =
        Complex.exp (Real.pi * Complex.I + Complex.I * Real.pi / (2 * r)) by
          rw [Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]]
      convert h using 2
      push_cast
      field_simp
      ring
    · have h2 : Nat.Coprime (2 * r + 1) 2 := by
        rw [Nat.coprime_comm, Nat.coprime_two_left]
        exact ⟨r, rfl⟩
      rw [show 4 * r = 2 * (2 * r) by ring]
      exact h2.mul_right ((Nat.coprime_self_add_left).2 (Nat.coprime_one_left _))
  · have h0 : Tendsto (fun r : ℕ => Complex.I * Real.pi / (2 * r)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (Complex.I * Real.pi / 2)
      rw [mul_zero] at h
      refine h.congr fun r => ?_
      ring
    simpa using ((Complex.continuous_exp.tendsto 0).comp h0).neg

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- If the region integrals hold in genus `g`, the values of the normalised traces of a banded
link in `S × S¹` tend to the mean of the products of the negated traces on the sheets. -/
theorem tendsto_linkTrace_of_regionIntegral {g : ℕ} (hg : 2 ≤ g) (hC : HasRegionIntegrals g)
    (Sg : Surface.ClosedOriented S g) {o : Manifold.Orientation (𝓡 3) M} {φ : M → S × Circle}
    (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {k : ℕ} {K : Knot.Link (𝓡 3) M k} (TK : Knot.Tube K) (s₀ : S)
    [MeasurableSpace (RepSpace (FundamentalGroup S s₀))]
    [BorelSpace (RepSpace (FundamentalGroup S s₀))]
    (ι : C(S, M)) (hι : ∀ s, φ (ι s) = (s, 1))
    (γ : Fin k → FundamentalGroup M (ι s₀))
    (hγ : ∀ i, ∃ c : C(Circle, M), (∀ t : ℝ, c (Circle.exp t) = K i t) ∧
      FundamentalGroup.RepresentsLoop (γ i) c)
    (tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (htr : ∀ r : ℕ, 2 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      WRT.IsLinkTrace A r o TK (tr (2 * r)))
    (z : ℕ → ℂ)
    (hz : ∀ r : ℕ, 2 ≤ r → ∀ ev : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ) →+* ℂ,
      ev (AdjoinRoot.root _) = -Complex.exp (Complex.I * Real.pi / (2 * r)) →
      z r = ev (tr (2 * r))) :
    Tendsto z atTop (𝓝 ((1 /
        (2 * (liouvilleMeasure g (FundamentalGroup S s₀) univ).toReal) *
      RepSpace.sheetIntegral g (FundamentalGroup.map ι s₀)
        fun y => ∏ i, -RepSpace.trace (γ i) y : ℝ) : ℂ)) := by
  classical
  obtain ⟨X, _, N, _, e, Ψ, L, hn, hX, he, hcurve, hval⟩ := exists_linkModel Sg hφ TK
  obtain ⟨⟨ψ, rfl⟩, -⟩ := hφ
  have : PathConnectedSpace X.carrier := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X.carrier
    exact pathConnectedSpace_iff_connectedSpace.2 ‹_›
  -- the groups of the model
  obtain ⟨e', he'⟩ := exists_mulEquiv_mapOfEq Ψ (rfl : Ψ s₀ = Ψ s₀)
  let F : M ≃ₜ X.carrier × Circle := ψ.toHomeomorph.trans (Ψ.prodCongr (Homeomorph.refl Circle))
  have hFι : ∀ s, F (ι s) = (Ψ s, 1) := fun s => by
    change Prod.map Ψ id (ψ (ι s)) = _
    rw [hι]
    rfl
  obtain ⟨eM, heM⟩ := exists_mulEquiv_mapOfEq F (hFι s₀)
  let _ : MeasurableSpace (RepSpace (FundamentalGroup X.carrier (Ψ s₀))) := borel _
  have : BorelSpace (RepSpace (FundamentalGroup X.carrier (Ψ s₀))) := ⟨rfl⟩
  have hsq : eM.toMonoidHom.comp (FundamentalGroup.map ι s₀) =
      (sliceHom (Ψ s₀)).comp e'.toMonoidHom := by
    refine MonoidHom.ext fun p => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heM, he']
    rw [show FundamentalGroup.mapOfEq (Ψ : C(S, X.carrier)) (rfl : Ψ s₀ = Ψ s₀) p =
      FundamentalGroup.map (Ψ : C(S, X.carrier)) s₀ p from FundamentalGroup.mapOfEq_rfl_apply _ p]
    induction p using Quotient.inductionOn with | _ p => ?_
    simp only [FundamentalGroup.mapOfEq_apply, sliceHom]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact hFι (p t)
  let γX : Fin L.numComponents → FundamentalGroup (X.carrier × Circle) (Ψ s₀, 1) :=
    fun i => eM (γ (Fin.cast hn i))
  have hγX : ∀ i, LoopRepresents (L.curve i) (γX i) := by
    intro i
    obtain ⟨i, rfl⟩ : ∃ j, Fin.cast hn.symm j = i := ⟨Fin.cast hn i, by simp⟩
    obtain ⟨c, hc, hrep⟩ := hγ i
    simp only [γX, Fin.cast_cast, Fin.cast_eq_self, heM]
    refine loopRepresents_mapOfEq hrep _ _ fun t => ?_
    rw [hcurve, hc]
    rfl
  have hsheet : RepSpace.sheetIntegral g (FundamentalGroup.map ι s₀)
        (fun y => ∏ i, -RepSpace.trace (γ i) y) =
      RepSpace.sheetIntegral g (sliceHom (Ψ s₀)) fun y => ∏ i, -RepSpace.trace (γX i) y := by
    refine sheetIntegral_congr e' eM hsq fun ρ => ?_
    refine Fintype.prod_equiv (finCongr hn.symm) _ _ fun i => ?_
    simp only [finCongr_apply, γX, Fin.cast_cast, Fin.cast_eq_self]
    rfl
  -- the generators and the volume
  obtain ⟨a₀, b₀, hab⟩ := Sg.isOfType.exists_isStandardGenerators s₀
  have hvol := (liouvilleMeasure_univ_pos_and_lt_top hab hg).2
  -- the combination and the graphs
  obtain ⟨m, a, C, b, L', hlift, hspan⟩ := exists_lift_combination_mk X.orientation L
  have : ∀ j, Fintype (C j).regions := fun j => ((C j).finite_regions X.orientation).fintype
  choose l rt n η hsides hcol hconn hχ hpar hη hint hI using fun j =>
    hC X hX (Ψ s₀) _ _ (hab.map_mulEquiv e') (C j)
  obtain ⟨A, hA, hprim, hAlim⟩ := exists_levelRoot
  have hsum : ∀ j, ∑ V : (C j).regions, n j V = 2 - 2 * (g : ℤ) := fun j => by
    rw [← (C j).finsum_regions_eq X.orientation hX (hχ j), ← finsum_set_coe_eq_finsum_mem,
      finsum_eq_sum_of_fintype]
  set Z := ∑' s : ℕ, 1 / ((s : ℝ) + 1) ^ (2 * g - 2) with hZdef
  let Λ : Fin m → ℝ := fun j => (1 + (-1) ^ (∑ i, b j i)) / 2 *
    ((-1) ^ (C j).numCurves * (∑' f : UnitColourings (l j) (rt j),
      ∏ V : (C j).regions, (f.1 V : ℝ) ^ n j V) / Z)
  have hΛ : ∀ j, Tendsto (fun r => graphSum (l j) (rt j) (b j)
      (fun V : (C j).regions => n j V) (A r) r /
      ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim (A r) s ^ (2 - 2 * (g : ℤ))) atTop
      (𝓝 ((Λ j : ℝ) : ℂ)) := fun j => by
    have h := tendsto_graphSum_div (b := b j) (n := fun V : (C j).regions => n j V)
      (hconn j) hg (hsum j) A fun r _ => hA r
    rwa [tsum_congr (colouringWeight_eq_of_parity (hpar j)), tsum_mul_left, Fintype.card_fin] at h
  -- the values of the traces
  have hev : ∀ r, 2 ≤ r →
      (cyclotomic (2 * (2 * r)) ℚ).eval₂ (algebraMap ℚ ℂ) (A r : ℂ) = 0 := fun r hr => by
    have h := (hprim r hr).isRoot_cyclotomic (by omega : 0 < 4 * r)
    rw [← map_cyclotomic _ (algebraMap ℚ ℂ), IsRoot, eval_map] at h
    rwa [← mul_assoc]
  have hlim := tendsto_of_combination hX e he hlift hspan l rt hsides hcol n hχ A
    (fun r hr => hprim r (by omega)) hAlim (fun j => (Λ j : ℂ)) hΛ z fun r hr Φ hΦ => by
      obtain ⟨A₀, hA₀⟩ : IsUnit (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) :=
        (CyclicExpansion.isPrimitiveRoot_root_rat (2 * r) (by omega)).isUnit (by omega)
      set f := AdjoinRoot.lift _ _ (hev r (by omega)) with hf
      have hfroot : f (AdjoinRoot.root _) = A r := AdjoinRoot.lift_root _
      rw [hz r (by omega) f (by rw [hfroot, hA])]
      exact hval _ A₀ r _ (htr r (by omega) A₀ hA₀) f (A r)
        (Units.ext (by rw [Units.coe_map, MonoidHom.coe_coe, hA₀, hfroot]))
        (by rw [← mul_assoc]; exact hprim r (by omega)) Φ hΦ
  convert hlim using 2
  rw [hsheet, Complex.ofReal_mul,
    sheetIntegral_prod_neg_trace X.orientation g hlift (hspan (-1)) γX (fun i => Or.inl (hγX i))
      η hη hint, hvol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hI j]
  have hπ : (2 * (Real.pi : ℂ) ^ 2) ^ (g - 1) ≠ 0 :=
    pow_ne_zero _
      (mul_ne_zero two_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)))
  have hZ0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h0 => by
    have h := (liouvilleMeasure_univ_pos_and_lt_top hab hg).1
    have h' := ENNReal.toReal_pos h.1.ne' h.2.ne
    rw [hvol, h0] at h'
    simp at h'
  simp only [Λ]
  push_cast
  field_simp

end ConjectureProofs.SymplecticVolume
