import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredReframing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Other.Proofs.QuantumInvariant.WRT.StrongKirbyColour

/-!
# A root colour slid over a curled unknot of a strong Kirby colour

A link slid over a split unknot framed `ε` is a Hopf link. For a strong Kirby colour on the curled
unknot, this turns into an equation between the values of the clasp and the value of the unknot.
Both links enter only through braids that close to them, with any framings, up to labelled Markov
moves.

## Main results

* `Canon.CartanDatum.IsLinkColourValue.eq_sum_of_labelEquiv`
* `Canon.CartanDatum.IsStrongKirbyColour.sum_clasp_of_slide`
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation BraidGroup BraidWord TracedBraid

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}

open scoped Classical in
/-- The value of a framed link is read from any braid that differs by labelled Markov moves from a
closure of the link in some framing, the twists put right. -/
theorem IsLinkColourValue.eq_sum_of_labelEquiv {M : Link}
    {φ ψ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {hψ : ∀ i, IsFraming (M.curve i) (ψ i)}
    {C : Fin M.numComponents → Colour I ℂ} {x : ℂ}
    (h : D.IsLinkColourValue ζ ⟨M, φ, hφ⟩ C x) {m p : ℕ} {γ : BraidGroup m} {w' : BraidWord p}
    {f : Fin m → Fin M.numComponents} {f' : Fin p → Fin M.numComponents}
    (hl : γ.IsLabelledClosure ⟨M, ψ, hψ⟩ f) {h₁ h₂ : ℕ → Fin M.numComponents}
    (hh₁ : ∀ q : Fin m, h₁ q = f q) (hh₂ : ∀ q : Fin p, h₂ q = f' q)
    (hmove : LabelEquiv 0 ((⟨m, γ⟩ : Σ n, BraidGroup n), h₁) (⟨p, ofWord w'⟩, h₂))
    {value : (Fin M.numComponents → I → ℕ) → ℂ}
    (hv : ∀ g ∈ Fintype.piFinset fun j => (C j).support,
      IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
        (fun j => WeylModule D (D.quantumParameter ζ) (g j)) (ofWord w') f' (value g)) :
    x = ∑ g ∈ Fintype.piFinset fun j => (C j).support, (∏ j, C j (g j)) *
      (((D.rMatrixRoot ζ ^ ((∑ j, (⟨M, φ, hφ⟩ : SpatialFramedLink).framingNumber j *
          weylTwistExponent D (g j)) - crossingLabelSum (selfCrossingExponent D g) w' f') : ℂˣ) :
            ℂ) * value g) := by
  obtain ⟨hD, n, β, f₀, hl₀, -, value₀, hv₀, rfl⟩ := h
  refine Finset.sum_congr (Finset.ext fun g => by simp) fun g hg => congrArg _ ?_
  let ext : ℕ → Fin M.numComponents := fun q => if hq : q < n then f₀ ⟨q, hq⟩ else h₁ q
  have hext : ∀ q : Fin n, ext q = f₀ q := fun q => dif_pos q.isLt
  exact (hv₀ g (by simpa using hg)).eq_zpow_mul_of_labelEquiv hD (F := ⟨M, φ, hφ⟩) hl₀ hext hh₂
    ((hl₀.labelEquiv hl hext hh₁).trans hmove) (hv g hg)

omit [Fintype I] in
open scoped Classical in
/-- A sum over the colourings of two components, the second coloured by a single weight. -/
theorem sum_piFinset_pair {n : ℕ} {i j : Fin n} (hne : i ≠ j) (hij : ∀ k, k = i ∨ k = j)
    (Ω : Colour I ℂ) (κ : I → ℕ) (F : (Fin n → I → ℕ) → ℂ) :
    ∑ g ∈ Fintype.piFinset (fun k => (if k = j then Ω else Finsupp.single κ 1).support),
        (∏ k, (if k = j then Ω else Finsupp.single κ (1 : ℂ)) (g k)) * F g =
      ∑ μ ∈ Ω.support, Ω μ * F (fun k => if k = j then μ else κ) := by
  have huniv : (Finset.univ : Finset (Fin n)) = {i, j} := by
    ext k; simpa using hij k
  have hmem : ∀ g, g ∈ Fintype.piFinset (fun k => (if k = j then Ω else Finsupp.single κ 1).support)
      ↔ g i = κ ∧ g j ∈ Ω.support := fun g => by
    rw [Fintype.mem_piFinset]
    refine ⟨fun h => ⟨by simpa [hne, Finsupp.support_single] using h i,
      by simpa using h j⟩, fun h k => ?_⟩
    rcases hij k with rfl | rfl
    · simp [hne, h.1]
    · simpa using h.2
  refine Finset.sum_nbij' (fun g => g j) (fun μ k => if k = j then μ else κ)
    (fun g hg => ((hmem g).1 hg).2) (fun μ hμ => (hmem _).2 ⟨by simp [hne], by simpa using hμ⟩)
    (fun g hg => funext fun k => ?_) (fun μ _ => by simp) fun g hg => ?_
  · rcases hij k with rfl | rfl
    · simp [hne, ((hmem g).1 hg).1]
    · simp
  · have hg' : (fun k => if k = j then g j else κ) = g := funext fun k => by
      rcases hij k with rfl | rfl
      · simp [hne, ((hmem g).1 hg).1]
      · simp
    rw [huniv, Finset.prod_pair hne, hg']
    simp [hne, ((hmem g).1 hg).1]

open scoped Classical in
/-- The value of the split link of a curled unknot and an unknot of framing zero. -/
theorem IsLinkColourValue.eq_mul_of_splitUnknots (hD : D.IsFiniteType) {A : SpatialFramedLink}
    {i j : Fin A.numComponents} (hne : i ≠ j) (hij : ∀ k, k = i ∨ k = j) (ε : ℤˣ)
    (hAi : A.framingNumber i = 0) (hAj : A.framingNumber j = ε)
    {φ : Fin A.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ k, IsFraming (A.curve k) (φ k)}
    (hA : (inclusion (Nat.le_succ 2) (σ (n := 2) 0 ^ (ε : ℤ))).IsLabelledClosure
      ⟨A.toLink, φ, hφ⟩ ![j, j, i])
    {Ω : Colour I ℂ} {κ : I → ℕ} {x u : ℂ}
    (hx : D.IsLinkColourValue ζ A (fun k => if k = j then Ω else Finsupp.single κ 1) x)
    (hu : D.IsColourValue ζ (σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ()) (fun _ : Unit => Ω) u) :
    x = u * D.weylQuantumDimension (D.quantumParameter ζ) κ := by
  set v := D.quantumParameter ζ
  set s := D.rMatrixRoot ζ
  have hvs : s ^ D.weightDenominator = v := hD.rMatrixRoot_pow ζ
  obtain ⟨o, ho, ho'⟩ : ∃ o : Bool, σ (n := 2) 0 ^ (ε : ℤ) = ofWord [((0 : Fin 1), o)] ∧
      (if o then (1 : ℤ) else -1) = ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨true, by simp [ofWord], rfl⟩, ⟨false, by simp [ofWord], rfl⟩]
  have hinc : inclusion (Nat.le_succ 2) (σ (n := 2) 0 ^ (ε : ℤ)) =
      ofWord ([((0 : Fin 2), o)] : BraidWord 3) := by
    rw [ho]
    cases o <;> simp [ofWord, inclusion_σ]
  obtain ⟨-, vC, hvC, rfl⟩ := hu
  let valA : (Fin A.numComponents → I → ℕ) → ℂ := fun g =>
    vC (fun _ => g j) * D.weylQuantumDimension v (g i)
  let extA : ℕ → Fin A.numComponents := fun q => if q < 2 then j else i
  have hextA : ∀ q : Fin 3, extA q = ![j, j, i] q := by
    intro q; fin_cases q <;> rfl
  have hvA : ∀ g ∈ Fintype.piFinset fun k => ((if k = j then Ω else Finsupp.single κ 1) :
        Colour I ℂ).support,
      IsColouredInvariant D v s (fun k => WeylModule D v (g k))
        (ofWord ([((0 : Fin 2), o)] : BraidWord 3)) ![j, j, i] (valA g) := fun g hg => by
    obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule g hD hvs
      (σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => j) fun _ => rfl
    have hzz : vC (fun _ => g j) = z := IsColouredInvariant.eq_of_rename (g := g) hD
      (fun _ : Unit => j) (hvC _ (by
        simp only [Fintype.mem_piFinset] at hg ⊢
        intro; simpa using hg j)) hz
    have := hz.widen hD i
    rw [hinc, ← hzz, show Fin.snoc (α := fun _ => Fin A.numComponents) (fun _ : Fin 2 => j) i =
      ![j, j, i] from funext fun q => by fin_cases q <;> rfl] at this
    exact this
  have eA := IsLinkColourValue.eq_sum_of_labelEquiv (M := A.toLink) (φ := A.framing)
    (hφ := A.isFraming) hx (value := valA) (w' := ([((0 : Fin 2), o)] : BraidWord 3)) hA hextA hextA
    (hinc ▸ .refl _) hvA
  rw [sum_piFinset_pair hne hij] at eA
  have huniv : (Finset.univ : Finset (Fin A.numComponents)) = {i, j} := by
    ext k; simpa using hij k
  rw [eA, Finset.sum_mul]
  refine Finset.sum_nbij' (fun μ _ => μ) (fun g => g ())
    (fun μ hμ => by simpa [Fintype.mem_piFinset] using hμ)
    (fun g hg => by
      simp only [Fintype.mem_piFinset] at hg
      simpa using hg ())
    (fun μ _ => rfl) (fun g _ => rfl) fun μ _ => ?_
  simp only [valA, Finset.univ_unique, Finset.prod_singleton]
  rw [huniv, Finset.sum_pair hne]
  simp [hne, hAi, hAj, selfCrossingExponent, crossingLabelSum, left, right, ho']
  ring

open scoped Classical in
/-- The value of a curled clasp. -/
theorem IsLinkColourValue.eq_sum_of_clasp (hD : D.IsFiniteType) {B : SpatialFramedLink}
    {i j : Fin B.numComponents} (hne : i ≠ j) (hij : ∀ k, k = i ∨ k = j) (ε δ : ℤˣ)
    (hBi : B.framingNumber i = ε) (hBj : B.framingNumber j = ε)
    {ψ : Fin B.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hψ : ∀ k, IsFraming (B.curve k) (ψ k)} {m : ℕ} {γ : BraidGroup m}
    {f : Fin m → Fin B.numComponents} (hB : γ.IsLabelledClosure ⟨B.toLink, ψ, hψ⟩ f)
    {h₁ h₂ : ℕ → Fin B.numComponents} (hh₁ : ∀ p : Fin m, h₁ p = f p)
    (hh₂ : ∀ p : Fin 2, h₂ p = ![i, j] p)
    (hmove : LabelEquiv 0 ((⟨m, γ⟩ : Σ n, BraidGroup n), h₁)
      (⟨2, σ (n := 2) 0 ^ (2 * (δ : ℤ))⟩, h₂))
    {Ω : Colour I ℂ} {κ : I → ℕ} {H : (I → ℕ) → ℂ}
    (hH : ∀ μ ∈ Ω.support, IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
      (fun j : Fin 2 => WeylModule D (D.quantumParameter ζ) (![κ, μ] j))
      (σ (n := 2) 0 ^ (2 * (δ : ℤ))) id (H μ))
    {y : ℂ}
    (hy : D.IsLinkColourValue ζ B (fun k => if k = j then Ω else Finsupp.single κ 1) y) :
    y = ((D.rMatrixRoot ζ ^ weylTwistExponent D κ : ℂˣ) : ℂ) ^ (ε : ℤ) *
      ∑ μ ∈ Ω.support,
        Ω μ * ((D.rMatrixRoot ζ ^ weylTwistExponent D μ : ℂˣ) : ℂ) ^ (ε : ℤ) * H μ := by
  set v := D.quantumParameter ζ
  set s := D.rMatrixRoot ζ
  have hvs : s ^ D.weightDenominator = v := hD.rMatrixRoot_pow ζ
  obtain ⟨o, hw'⟩ : ∃ o : Bool, σ (n := 2) 0 ^ (2 * (δ : ℤ)) =
      ofWord [((0 : Fin 1), o), ((0 : Fin 1), o)] := by
    rcases Int.units_eq_one_or δ with rfl | rfl
    exacts [⟨true, by simp [ofWord, sq]⟩, ⟨false, by simp [ofWord, sq]⟩]
  let valB : (Fin B.numComponents → I → ℕ) → ℂ := fun g => H (g j)
  have hvB : ∀ g ∈ Fintype.piFinset fun k => ((if k = j then Ω else Finsupp.single κ 1) :
        Colour I ℂ).support,
      IsColouredInvariant D v s (fun k => WeylModule D v (g k))
        (ofWord ([((0 : Fin 1), o), ((0 : Fin 1), o)] : BraidWord 2)) ![i, j]
        (valB g) := fun g hg => by
    rw [← hw']
    simp only [Fintype.mem_piFinset] at hg
    have hgi : g i = κ := by simpa [hne, Finsupp.support_single] using hg i
    have hgj : g j ∈ Ω.support := by simpa using hg j
    obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule g hD hvs
      (σ (n := 2) 0 ^ (2 * (δ : ℤ))) (![i, j] ∘ id) fun q => by
        rcases Int.units_eq_one_or δ with rfl | rfl <;> simp [sq]
    have hgfun : ![κ, g j] = g ∘ ![i, j] := funext fun q => by fin_cases q <;> simp [hgi]
    have hH' : IsColouredInvariant D v s (fun q => WeylModule D v ((g ∘ ![i, j]) q))
        (σ (n := 2) 0 ^ (2 * (δ : ℤ))) id (H (g j)) := hgfun ▸ hH _ hgj
    show IsColouredInvariant D v s _ _ _ (H (g j))
    exact (IsColouredInvariant.eq_of_rename (g := g) hD ![i, j] hH' hz).symm ▸ hz
  have eB := IsLinkColourValue.eq_sum_of_labelEquiv (M := B.toLink) (φ := B.framing)
    (hφ := B.isFraming) hy (p := 2) (w' := ([((0 : Fin 1), o), ((0 : Fin 1), o)] : BraidWord 2))
    (value := valB) hB hh₁ hh₂ (hw' ▸ hmove) hvB
  rw [sum_piFinset_pair hne hij] at eB
  have huniv : (Finset.univ : Finset (Fin B.numComponents)) = {i, j} := by
    ext k; simpa using hij k
  rw [eB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [valB]
  have hcross : crossingLabelSum (selfCrossingExponent D fun k => if k = j then μ else κ)
      [((0 : Fin 1), o), ((0 : Fin 1), o)] ![i, j] = 0 := by
    simp [hne, hne.symm, selfCrossingExponent, crossingLabelSum, labelBelow, left, right]
  rw [huniv, Finset.sum_pair hne, hcross, sub_zero]
  simp only [if_neg hne, if_true]
  simp only [hBi, hBj]
  rw [zpow_add, Units.val_mul, mul_comm (ε : ℤ), zpow_mul, mul_comm (ε : ℤ), zpow_mul]
  simp only [Units.val_zpow_eq_zpow_val]
  ring

/-- The slide of an unknot of a root colour over a curled unknot of a strong Kirby colour, both
links given by closures up to labelled Markov moves: the curled clasp over the colour has the
value of the curl times the unknot. -/
theorem IsStrongKirbyColour.sum_clasp_of_slide {Ω : Colour I ℂ}
    (hΩ : D.IsStrongKirbyColour ζ Ω) {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents}
    (hs : A.IsOrientedBandSlide B e i j) (hij : ∀ k, k = i ∨ k = j) (ε δ : ℤˣ)
    (hAi : A.linkingMatrix i i = 0) (hAj : A.linkingMatrix j j = ε)
    (hAij : A.linkingMatrix i j = 0)
    {φ : Fin A.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ k, IsFraming (A.curve k) (φ k)}
    (hA : (inclusion (Nat.le_succ 2) (σ (n := 2) 0 ^ (ε : ℤ))).IsLabelledClosure
      ⟨A.toLink, φ, hφ⟩ ![j, j, i])
    {ψ : Fin B.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hψ : ∀ k, IsFraming (B.curve k) (ψ k)} {m : ℕ} {γ : BraidGroup m}
    {f : Fin m → Fin B.numComponents} (hB : γ.IsLabelledClosure ⟨B.toLink, ψ, hψ⟩ f)
    {h₁ h₂ : ℕ → Fin B.numComponents} (hh₁ : ∀ p : Fin m, h₁ p = f p)
    (hh₂ : ∀ p : Fin 2, h₂ p = ![e i, e j] p)
    (hmove : LabelEquiv 0 ((⟨m, γ⟩ : Σ n, BraidGroup n), h₁)
      (⟨2, σ (n := 2) 0 ^ (2 * (δ : ℤ))⟩, h₂))
    {κ : I → ℕ} (hκ : (fun i => (κ i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom)
    {H : (I → ℕ) → ℂ}
    (hH : ∀ μ ∈ Ω.support, IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
      (fun j : Fin 2 => WeylModule D (D.quantumParameter ζ) (![κ, μ] j))
      (σ (n := 2) 0 ^ (2 * (δ : ℤ))) id (H μ))
    {u : ℂ} (hu : D.IsColourValue ζ (σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
      (fun _ : Unit => Ω) u) :
    ∑ μ ∈ Ω.support, Ω μ * ((D.rMatrixRoot ζ ^ weylTwistExponent D μ : ℂˣ) : ℂ) ^ (ε : ℤ) * H μ =
      u * (((D.rMatrixRoot ζ ^ weylTwistExponent D κ : ℂˣ) : ℂ) ^ (-(ε : ℤ)) *
        D.weylQuantumDimension (D.quantumParameter ζ) κ) := by
  classical
  have hD : D.IsFiniteType := hΩ.1.1.1.1
  obtain ⟨δ', φ', hband, -⟩ := id hs
  have hne : i ≠ j := hband.1
  obtain ⟨a, b, h₀, -, h₂'⟩ :=
    SpatialFramedLink.exists_linkingMatrix_of_isBandedAlong hband
  have hdiag : ∀ (G : SpatialFramedLink) k, G.linkingMatrix k k = G.framingNumber k :=
    fun G k => dif_pos rfl
  have hBi : B.framingNumber (e i) = (ε : ℤ) := by
    rw [← hdiag, h₂', hAi, hAj, hAij]; ring
  have hBj : B.framingNumber (e j) = (ε : ℤ) := by
    rw [← hdiag, h₀ j j hne.symm hne.symm, hAj]
  set C : Fin A.numComponents → Colour I ℂ := fun k => if k = j then Ω else Finsupp.single κ 1
  have hroot : ∀ k, k ≠ j → D.IsRootColour (C k) := fun k hk w hw => by
    obtain rfl : w = κ := by simpa [C, hk, Finsupp.support_single] using hw
    exact hκ
  obtain ⟨x, hx⟩ := exists_isLinkColourValue hD ζ A C
  obtain ⟨y, hy⟩ := exists_isLinkColourValue hD ζ B (C ∘ e.symm)
  have hxy : x = y := hΩ.1.2 A B e i j C x y hs (if_pos rfl) hroot hx hy
  have hijB : ∀ k, k = e i ∨ k = e j := fun k => by
    rcases hij (e.symm k) with h | h
    exacts [.inl (by simp [← h]), .inr (by simp [← h])]
  have hCB : (C ∘ e.symm) = fun k => if k = e j then Ω else Finsupp.single κ 1 := funext fun k => by
    simp [C, Equiv.symm_apply_eq]
  rw [hdiag] at hAi hAj
  have eA := hx.eq_mul_of_splitUnknots hD hne hij ε hAi hAj hA hu
  have eB := (hCB ▸ hy).eq_sum_of_clasp hD (e.injective.ne hne) hijB ε δ hBi hBj hB hh₁ hh₂
    hmove hH
  rw [zpow_neg, mul_left_comm, ← eA, hxy, eB, inv_mul_cancel_left₀]
  exact zpow_ne_zero _ (Units.ne_zero _)

end Canon.CartanDatum

end
