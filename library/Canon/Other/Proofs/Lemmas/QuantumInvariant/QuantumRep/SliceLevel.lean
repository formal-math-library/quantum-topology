import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LetterWord
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTangle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Paths
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SliceWord
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Finiteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SideCurves
import Canon.Other.Proofs.QuantumInvariant.WRT.TracePolynomial

/-!
# The letters on the slice of a coloured point

Operators of the state space of genus `g + 1` that follow the diffeomorphisms of the letters and
are products of scalars of finite order and of twist operators of curves beside the chord keep the
slice. If the image of the class of a word has finite order, so has the product of their
restrictions along it; and a petal model of the state space whose interior combs lie in the slice
gives one of the slice, on whose combs the restrictions act as the operators do.

## Main results

* `Canon.QuantumRep.exists_restrict_mem_closure`;
* `Canon.QuantumRep.exists_isOfFinOrder_restrict`;
* `Canon.QuantumRep.exists_sliceLevel`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

open StandardSurface HandlebodyProfile RegularFunction StrandShift BHMVPlanar
open TL (petalMultiplicity)

/-- The scalars of finite order and the twist operators of the curves right of the first chord. -/
def besideTwists (A : ℂˣ) (g r : ℕ) : Set (Module.End ℂ (bhmvStateSpace ℂ A [g + 1])) :=
  {T | (∃ c : ℂ, IsOfFinOrder c ∧ T = algebraMap ℂ _ c) ∨
    ∃ κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)), (∀ p ∈ κ.range, 9 / 2 < incl p 0) ∧
      T = Polynomial.aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ ℂ A κ.flatLift)) (Skein.twistPolynomial A r)}

variable {g r : ℕ} {A : ℂˣ}

/-- A product of such operators keeps every part kept by the punctured surface, and is there a
product of operators of finite order of its coloured action. -/
theorem exists_restrict_mem_closure (hg : 0 < g) (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    {c : ↥(((({base g} : Finset (Surface g))) : Set (Surface g))) →
      suTwoColours (orderOf (A ^ 4))} {W : Submodule ℂ (bhmvStateSpace ℂ A [g + 1])}
    (hW : ∀ y, ∀ v ∈ W, sideRepresentation (G := StandardCollar.surface (g + 1)) ℂ A
      (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
      (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg) y v ∈ W)
    (hc : ∀ (p : ↥(((({base g} : Finset (Surface g))) : Set (Surface g))))
      (γ : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))),
      γ.IsPeripheralAt (p : Surface g) → ∀ v ∈ W,
        sideRepresentation (G := StandardCollar.surface (g + 1)) ℂ A
          (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
          (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg)
          (SkeinAlgebra.mk _ ℂ A γ.flatLift) v = meridianEigenvalue A (c p) • v)
    {T : Module.End ℂ (bhmvStateSpace ℂ A [g + 1])}
    (hT : T ∈ Submonoid.closure (besideTwists A g r)) :
    ∃ hm : ∀ v ∈ W, T v ∈ W, T.restrict hm ∈ Submonoid.closure
      {T : Module.End ℂ W | IsOfFinOrder T ∧ T ∈ Set.range (colouredSideAction hW hc)} := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  induction hT using Submonoid.closure_induction with
  | mem T hT =>
    rcases hT with ⟨c, hc', rfl⟩ | ⟨κ, hκ, rfl⟩
    · exact ⟨fun v hv => Submodule.smul_mem _ c hv, Submonoid.subset_closure
        ⟨(MonoidHom.isOfFinOrder (algebraMap ℂ (Module.End ℂ W)).toMonoidHom hc' :),
          algebraMap ℂ _ c, AlgHom.commutes _ c⟩⟩
    · exact ⟨aeval_flatLift_mem hg hW hκ _, Submonoid.subset_closure
        ⟨isOfFinOrder_restrict_twistPolynomial hA hr hrC κ _,
          restrict_aeval_mem_range_colouredSideAction hg hW hc hκ _⟩⟩
  | one => exact ⟨fun v hv => hv, one_mem _⟩
  | mul T T' _ _ hT hT' =>
    obtain ⟨hm, hT⟩ := hT
    obtain ⟨hm', hT'⟩ := hT'
    exact ⟨fun v hv => hm _ (hm' v hv), (mul_mem hT hT' :)⟩

variable {j : ℕ}

/-- If the image of the class of a word has finite order, so has the product along the word of the
restrictions to the slice of operators following its letters. -/
theorem exists_isOfFinOrder_restrict (hg : 2 ≤ g) (hjr : j + 2 ≤ r)
    (hA : IsPrimitiveRoot A (4 * r))
    (cls : (Fin g × Bool) × List (Fin g × ℤ) → FundamentalGroup (Surface g) (base g))
    (fU : Fin g → Bool → markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)))
    (fD : Fin g → markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)))
    (ps : List ((Fin g × Bool) × List (Fin g × ℤ)))
    (hpush : ∀ p ∈ ps, ∃ φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g, IsPointPush (base g) (cls p) φ ∧
      ∀ x, ((conjugateLetter fU fD p : markedDiffeomorphismGroup
        (StandardCollar.orientation g) (({base g} : Finset (Surface g)) : Set (Surface g))) :
        Surface g ≃ₜ Surface g) x = φ x)
    (hdiag : ∃ (ι : Type) (_ : Finite ι) (b : Module.Basis ι ℂ (petalSlice A g j)),
      ∀ Z : Module.End ℂ (petalSlice A g j),
        (∀ (κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)))
          (_ : ∀ p ∈ κ.range, 9 / 2 < incl p 0)
          (hm : ∀ v ∈ petalSlice A g j, bhmvRepresentation ℂ A
            (StandardCollar.isBoundaryCollar (g + 1)) (SkeinAlgebra.mk _ ℂ A κ.flatLift) v ∈
              petalSlice A g j),
          Commute Z ((bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
            (SkeinAlgebra.mk _ ℂ A κ.flatLift)).restrict hm)) →
        ∀ i, ∃ z : ℂ, Z (b i) = z • b i)
    (U₀ : Fin g → Bool → Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))
    (D₀ : Fin g → (Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))ˣ)
    (hU₀ : ∀ i pos, Intertwines (G := StandardCollar.surface (g + 1))
        (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
        (injective_sideEmbedding (by omega)) (isOrientationPreserving_sideEmbedding (by omega))
        (petalSlice A g j) (fU i pos) (U₀ i pos))
    (hD₀ : ∀ k, Intertwines (G := StandardCollar.surface (g + 1))
        (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
        (injective_sideEmbedding (by omega)) (isOrientationPreserving_sideEmbedding (by omega))
        (petalSlice A g j) (fD k) (D₀ k : Module.End ℂ _) ∧
      Intertwines (G := StandardCollar.surface (g + 1))
        (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
        (injective_sideEmbedding (by omega)) (isOrientationPreserving_sideEmbedding (by omega))
        (petalSlice A g j) (fD k)⁻¹ (((D₀ k)⁻¹ : (Module.End ℂ _)ˣ) : Module.End ℂ _))
    (htwists : ∀ T : Module.End ℂ (bhmvStateSpace ℂ A [g + 1]),
      ((∃ i pos, T = U₀ i pos) ∨ ∃ k, T = D₀ k ∨ T = ((D₀ k)⁻¹ : (Module.End ℂ _)ˣ)) →
      T ∈ Submonoid.closure (besideTwists A g r))
    {ρ} (hρ : IsSurfaceGroupImage (StandardCollar.orientation g) (base g) A (ps.map cls).prod ρ)
    (hfin : IsOfFinOrder ρ) :
    ∃ (U : Fin g → Bool → Module.End ℂ (petalSlice A g j))
      (Dt : Fin g → (Module.End ℂ (petalSlice A g j))ˣ),
      (∀ i pos (v : petalSlice A g j), (U i pos v : bhmvStateSpace ℂ A [g + 1]) = U₀ i pos v) ∧
      (∀ m (v : petalSlice A g j),
        ((Dt m : Module.End ℂ (petalSlice A g j)) v : bhmvStateSpace ℂ A [g + 1]) =
          (D₀ m : Module.End ℂ (bhmvStateSpace ℂ A [g + 1])) v) ∧
      IsOfFinOrder (ps.map (letterOperator U Dt)).prod := by
  have hg0 : 0 < g := by omega
  have hA4 : orderOf (A ^ 4) = r := (hA.pow (a := 4) (by omega) rfl).eq_orderOf.symm
  let n : suTwoColours (orderOf (A ^ 4)) := ⟨j, Finset.mem_range.2 (by omega)⟩
  have hW := fun y (v : bhmvStateSpace ℂ A [g + 1]) hv =>
    sideRepresentation_mem_petalSlice (j := j) hg0 y (v := v) hv
  have hc : ∀ (p : ↥(((({base g} : Finset (Surface g))) : Set (Surface g))))
      (γ : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))),
      γ.IsPeripheralAt (p : Surface g) → ∀ v ∈ petalSlice A g j,
        sideRepresentation (G := StandardCollar.surface (g + 1)) ℂ A
          (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg0)
          (injective_sideEmbedding hg0) (isOrientationPreserving_sideEmbedding hg0)
          (SkeinAlgebra.mk _ ℂ A γ.flatLift) v = meridianEigenvalue A n • v := by
    rintro ⟨p, hp⟩ γ hγ v hv
    obtain rfl : p = base g := by simpa using hp
    exact sideRepresentation_flatLift_of_isPeripheralAt hg0 hγ hv
  have hrest := fun {T} hT =>
    (exists_restrict_mem_closure (T := T) (c := fun _ => n) hg0 hA (by omega) hW hc hT)
  have : Module.Finite ℂ (bhmvStateSpace ℂ A [g + 1]) :=
    finite_bhmvStateSpace (orderOf_pos_iff.1 (hA.eq_orderOf ▸ by omega)) (fun h => by
      have := Nat.le_of_dvd (by norm_num) (hA.eq_orderOf ▸ orderOf_dvd_of_pow_eq_one h)
      omega) [g + 1]
  let Dt : Fin g → (Module.End ℂ (petalSlice A g j))ˣ := fun k =>
    ⟨(D₀ k : Module.End ℂ _).restrict (hD₀ k).1.mapsTo,
      (((D₀ k)⁻¹ : (Module.End ℂ _)ˣ) : Module.End ℂ _).restrict (hD₀ k).2.mapsTo,
      LinearMap.ext fun v => Subtype.ext (by
        exact LinearMap.congr_fun (D₀ k).mul_inv (v : bhmvStateSpace ℂ A [g + 1])),
      LinearMap.ext fun v => Subtype.ext (by
        exact LinearMap.congr_fun (D₀ k).inv_mul (v : bhmvStateSpace ℂ A [g + 1]))⟩
  refine ⟨fun i pos => (U₀ i pos).restrict (hU₀ i pos).mapsTo, Dt, fun _ _ _ => rfl,
    fun _ _ => rfl, ?_⟩
  obtain ⟨ι, hι, b, hb⟩ := hdiag
  refine isOfFinOrder_prod_letterOperator n hW hc b (fun Z hZ => hb Z fun κ hκ hm => ?_)
    (fun T hT => hT.1) (fun T hT => hT.2)
    (fun i pos => ⟨(hrest (htwists _ (.inl ⟨i, pos, rfl⟩))).2, _, hU₀ i pos, rfl⟩)
    (fun k => ⟨⟨(hrest (htwists _ (.inr ⟨k, .inl rfl⟩))).2, _, (hD₀ k).1, rfl⟩,
      (hrest (htwists _ (.inr ⟨k, .inr rfl⟩))).2, _, (hD₀ k).2, rfl⟩) cls ps hpush hρ hfin
  simpa using commute_restrict_aeval hg0 hW hc hκ hZ Polynomial.X

/-- A petal model of the state space whose interior combs lie in the slice gives a model of the
slice with operators of the letters, whose product along a word has finite order when the image of
the class of the word has. -/
theorem exists_sliceLevel (hg : 2 ≤ g) (hjr : j + 2 ≤ r) (hA : IsPrimitiveRoot A (4 * r))
    (cls : (Fin g × Bool) × List (Fin g × ℤ) → FundamentalGroup (Surface g) (base g))
    (fU : Fin g → Bool → markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)))
    (fD : Fin g → markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)))
    (ps : List ((Fin g × Bool) × List (Fin g × ℤ)))
    (hpush : ∀ p ∈ ps, ∃ φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g, IsPointPush (base g) (cls p) φ ∧
      ∀ x, ((conjugateLetter fU fD p : markedDiffeomorphismGroup
        (StandardCollar.orientation g) (({base g} : Finset (Surface g)) : Set (Surface g))) :
        Surface g ≃ₜ Surface g) x = φ x)
    {δ : ℂ} (M₀ : (TL.stableStrands δ).PetalModel j g (bhmvStateSpace ℂ A [g + 1]))
    (hM₀ : ∀ a x, M₀.v a ((TL.stableStrands δ).projection (A ^ 2) j * x) = M₀.v a x)
    (hmem : ∀ σ, IsInterior j r 0 σ → ∀ l, combVector M₀ A σ l ∈ petalSlice A g j)
    (hli : ∀ w : ℕ, LinearIndependent ℂ
      (fun x : combPoints g j r w × Fin (j + 1) => combVector M₀ A x.1 x.2))
    (hdiag : ∃ (ι : Type) (_ : Finite ι) (b : Module.Basis ι ℂ (petalSlice A g j)),
      ∀ Z : Module.End ℂ (petalSlice A g j),
        (∀ (κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)))
          (_ : ∀ p ∈ κ.range, 9 / 2 < incl p 0)
          (hm : ∀ v ∈ petalSlice A g j, bhmvRepresentation ℂ A
            (StandardCollar.isBoundaryCollar (g + 1)) (SkeinAlgebra.mk _ ℂ A κ.flatLift) v ∈
              petalSlice A g j),
          Commute Z ((bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
            (SkeinAlgebra.mk _ ℂ A κ.flatLift)).restrict hm)) →
        ∀ i, ∃ z : ℂ, Z (b i) = z • b i)
    (U₀ : Fin g → Bool → Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))
    (D₀ : Fin g → (Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))ˣ)
    (hU₀ : ∀ i pos, Intertwines (G := StandardCollar.surface (g + 1))
        (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
        (injective_sideEmbedding (by omega)) (isOrientationPreserving_sideEmbedding (by omega))
        (petalSlice A g j) (fU i pos) (U₀ i pos))
    (hD₀ : ∀ k, Intertwines (G := StandardCollar.surface (g + 1))
        (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
        (injective_sideEmbedding (by omega)) (isOrientationPreserving_sideEmbedding (by omega))
        (petalSlice A g j) (fD k) (D₀ k : Module.End ℂ _) ∧
      Intertwines (G := StandardCollar.surface (g + 1))
        (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
        (injective_sideEmbedding (by omega)) (isOrientationPreserving_sideEmbedding (by omega))
        (petalSlice A g j) (fD k)⁻¹ (((D₀ k)⁻¹ : (Module.End ℂ _)ˣ) : Module.End ℂ _))
    (htwists : ∀ T : Module.End ℂ (bhmvStateSpace ℂ A [g + 1]),
      ((∃ i pos, T = U₀ i pos) ∨ ∃ k, T = D₀ k ∨ T = ((D₀ k)⁻¹ : (Module.End ℂ _)ˣ)) →
      T ∈ Submonoid.closure (besideTwists A g r))
    (w₀ : ℕ) (ex : Fin g → Bool → ℤ) (k : ℤ)
    (hUc : ∀ i pos σ, IsInterior j r w₀ σ → ∀ l, U₀ i pos (combVector M₀ A σ l) =
      ((A ^ ex i pos : ℂˣ) : ℂ) • M₀.v ((HandleLetter.upper i pos).colours j (petalColours σ))
        ((TL.stableStrands δ).letterMove A j (petalColours σ) (.upper i pos) *
          (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g)))
    (hDc : ∀ m σ, IsInterior j r 0 σ → ∀ l,
      (D₀ m : Module.End ℂ _) (combVector M₀ A σ l) =
        ((-1 : ℂ) ^ σ (.inl m) * (A : ℂ) ^ (σ (.inl m) ^ 2 + 2 * σ (.inl m))) •
          combVector M₀ A σ l)
    {D : LinkDiagram} {S : Finset D.Component}
    (htr : ∀ (U : Fin g → Bool → Module.End ℂ (petalSlice A g j))
      (Dt : Fin g → (Module.End ℂ (petalSlice A g j))ˣ),
      (∀ i pos (v : petalSlice A g j), (U i pos v : bhmvStateSpace ℂ A [g + 1]) = U₀ i pos v) →
      (∀ m (v : petalSlice A g j),
        ((Dt m : Module.End ℂ (petalSlice A g j)) v : bhmvStateSpace ℂ A [g + 1]) =
          (D₀ m : Module.End ℂ (bhmvStateSpace ℂ A [g + 1])) v) →
      ∀ t : ℂ, D.IsNormalisedTrace S (j + 1) (2 * r) A t → t = ((A ^ k : ℂˣ) : ℂ) *
        LinearMap.trace ℂ (petalSlice A g j) (ps.map (letterOperator U Dt)).prod /
          ((∑ a : Fin g → Fin (r - 1),
            petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ) : ℂ))
    (hdim : Module.finrank ℂ (petalSlice A g j) ≤
      ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j)
    {ρ} (hρ : IsSurfaceGroupImage (StandardCollar.orientation g) (base g) A (ps.map cls).prod ρ)
    (hfin : IsOfFinOrder ρ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (M : (TL.stableStrands δ).PetalModel j g V) (U : Fin g → Bool → Module.End ℂ V)
      (Dt : Fin g → (Module.End ℂ V)ˣ),
      (∀ a x, M.v a ((TL.stableStrands δ).projection (A ^ 2) j * x) = M.v a x) ∧
      (∀ i pos σ, IsInterior j r w₀ σ → ∀ l, U i pos (combVector M A σ l) =
        ((A ^ ex i pos : ℂˣ) : ℂ) • M.v ((HandleLetter.upper i pos).colours j (petalColours σ))
          ((TL.stableStrands δ).letterMove A j (petalColours σ) (.upper i pos) *
            (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g))) ∧
      (∀ m σ, IsInterior j r 0 σ → ∀ l, (Dt m : Module.End ℂ V) (combVector M A σ l) =
        ((-1 : ℂ) ^ σ (.inl m) * (A : ℂ) ^ (σ (.inl m) ^ 2 + 2 * σ (.inl m))) •
          combVector M A σ l) ∧
      IsOfFinOrder (ps.map (letterOperator U Dt)).prod ∧
      (∀ t : ℂ, D.IsNormalisedTrace S (j + 1) (2 * r) A t → t = ((A ^ k : ℂˣ) : ℂ) *
        LinearMap.trace ℂ V (ps.map (letterOperator U Dt)).prod /
          ((∑ a : Fin g → Fin (r - 1),
            petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ) : ℂ)) ∧
      Module.finrank ℂ V ≤
        ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j ∧
      ∀ w : ℕ, LinearIndependent ℂ
        (fun x : combPoints g j r w × Fin (j + 1) => combVector M A x.1 x.2) := by
  obtain ⟨U, Dt, hU, hDt, hfinU⟩ := exists_isOfFinOrder_restrict hg hjr hA cls fU fD ps hpush hdiag
    U₀ D₀ hU₀ hD₀ htwists hρ hfin
  obtain ⟨π, hπ⟩ := (LinearMap.id : petalSlice A g j →ₗ[ℂ] petalSlice A g j).exists_extend
  have : Module.Finite ℂ (bhmvStateSpace ℂ A [g + 1]) :=
    finite_bhmvStateSpace (orderOf_pos_iff.1 (hA.eq_orderOf ▸ by omega)) (fun h => by
      have := Nat.le_of_dvd (by norm_num) (hA.eq_orderOf ▸ orderOf_dvd_of_pow_eq_one h)
      omega) [g + 1]
  have hπ' : ∀ (v : bhmvStateSpace ℂ A [g + 1]) (hv : v ∈ petalSlice A g j), π v = ⟨v, hv⟩ :=
    fun v hv => LinearMap.congr_fun hπ ⟨v, hv⟩
  let M : (TL.stableStrands δ).PetalModel j g (petalSlice A g j) :=
    ⟨fun a => π ∘ₗ M₀.v a, fun a i c k x h₁ h₂ h₃ =>
      congrArg π (M₀.slideLeft a i c k x h₁ h₂ h₃), fun a i c k x h₁ h₂ h₃ =>
      congrArg π (M₀.slideRight a i c k x h₁ h₂ h₃)⟩
  have hint : ∀ {w} {σ : CombIndex g → ℤ}, IsInterior j r w σ → IsInterior j r 0 σ :=
    fun {w σ} h => h.mono (Nat.zero_le _)
  have hcomb : ∀ σ, IsInterior j r 0 σ → ∀ l,
      ((combVector M A σ l : petalSlice A g j) : bhmvStateSpace ℂ A [g + 1]) =
        combVector M₀ A σ l :=
    fun σ hσ l => congrArg Subtype.val (hπ' _ (hmem σ hσ l))
  refine ⟨petalSlice A g j, inferInstance, inferInstance, inferInstance, M,
    U, Dt,
    fun a x => congrArg π (hM₀ a x), fun i pos σ hσ l => ?_, fun m σ hσ l => Subtype.ext ?_, ?_,
    htr U Dt hU hDt, hdim, fun w => ?_⟩
  · have h := (hU₀ i pos).mapsTo _ (hmem σ (hint hσ) l)
    rw [hUc i pos σ hσ l] at h
    refine Eq.trans ?_ ((hπ' _ h).symm.trans (map_smul π _ _))
    refine Subtype.ext ?_
    rw [hU, hcomb σ (hint hσ) l, hUc i pos σ hσ l]
  · rw [Submodule.coe_smul, hDt, hcomb σ hσ l, hDc m σ hσ l]
  · exact hfinU
  · refine LinearIndependent.of_comp (petalSlice A g j).subtype ?_
    have e : ((petalSlice A g j).subtype ∘ fun x : combPoints g j r w × Fin (j + 1) =>
        combVector M A x.1 x.2) = fun x => combVector M₀ A x.1 x.2 :=
      funext fun x => hcomb _ (hint (by classical exact (Finset.mem_filter.1 x.1.2).2)) _
    rw [e]
    exact hli w

end Canon.QuantumRep

end
