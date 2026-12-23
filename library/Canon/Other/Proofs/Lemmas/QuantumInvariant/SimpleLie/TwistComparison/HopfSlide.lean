import Canon.Other.Proofs.Lemmas.Braid.SlidTwistBraid
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Framing.HomotopicNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidedSlide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.DrawnSite
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistComparison.SlideValue

/-!
# The Hopf slide of a strong Kirby colour

An unknot of framing zero, drawn by the closed word `σ₁ σ₁⁻¹ σ₀^±` beside a curled unknot, slides
at the positive letter of that word to a Hopf link. So a strong Kirby colour gives the clasp with a
root colour the value of the curl times that of the unknot.

## Main results

* `Canon.CartanDatum.IsStrongKirbyColour.sum_clasp`
-/

noncomputable section

open scoped Topology

namespace Canon

open BraidGroup BraidWord TracedBraid CableFormula

namespace SpatialFramedLink

/-- A braid closing to a link closes, in some framing, to every link isotopic to it in any
framing. -/
private theorem exists_isLabelledClosure_reframed {B C : SpatialFramedLink}
    {φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ k, IsFraming (C.curve k) (φ k)} {π : Fin C.numComponents ≃ Fin B.numComponents}
    (h : (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).IsIsotopicVia B π) {m : ℕ}
    {γ : BraidGroup m} {g : Fin m → Fin C.numComponents} (hg : γ.IsLabelledClosure C g) :
    ∃ (ψ : Fin B.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hψ : ∀ k, IsFraming (B.curve k) (ψ k)),
      γ.IsLabelledClosure ⟨B.toLink, ψ, hψ⟩ (π ∘ g) := by
  obtain ⟨θ, hr, H, -⟩ := h
  obtain ⟨ψ, hψ, hn⟩ := exists_framingNumber_eq_apply B.toLink fun k => C.framingNumber (π.symm k)
  exact ⟨ψ, hψ, hg.of_isIsotopicVia (isIsotopicVia_of_framingNumber_eq
    (F := C) (G := ⟨B.toLink, ψ, hψ⟩) π θ hr H fun k =>
      (hn (π k)).trans (by rw [π.symm_apply_apply]))⟩

end SpatialFramedLink

namespace BraidWord

/-- The two components through the top of a clasp may be named in either order. -/
private theorem labelEquiv_clasp_swap {κ : Type*} (o : Bool) (a b : κ) {g : ℕ → κ}
    (h₀ : g 0 = b) (h₁ : g 1 = a) :
    LabelEquiv 0 ((⟨2, lettersValue 2 [(0, o), (0, o)]⟩ : Σ n, BraidGroup n), g)
      (⟨2, lettersValue 2 [(0, o), (0, o)]⟩, fun q => if q = 0 then a else b) := by
  refine (LabelEquiv.trans (.rel _ _ (.conj 0 le_rfl _ _)) (.mk_congr ?_ fun x hx => ?_))
  · cases o <;> simp [lettersValue, letterElement, natGen_of_lt, gen_of_lt, mul_assoc]
  · rw [Function.comp_apply, strandPerm_apply _ hx, gen_of_lt (by norm_num), toPerm_σ]
    interval_cases x <;> simp [left, right, h₀, h₁]

end BraidWord

namespace BraidGroup

/-- The linking numbers of a closure of `σ₁ σ₁⁻¹ σ₀^±`. -/
private theorem linkingMatrix_of_slidTwist {o : Bool} {L : SpatialFramedLink}
    {i j : Fin L.numComponents} (hne : i ≠ j) (hij : ∀ k, k = i ∨ k = j)
    (h : (ofWord ([((1 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), o)] :
      BraidWord 3)).IsLabelledClosure L ![j, j, i]) :
    L.linkingMatrix j j = (if o then 1 else -1) ∧ L.linkingMatrix i j = 0 := by
  have hsum : ∀ Φ : Fin L.numComponents → ℤ, ∑ x, Φ x = Φ i + Φ j := fun Φ =>
    Fintype.sum_eq_add i j hne fun x hx => absurd (hij x) (by tauto)
  have hsymm : L.linkingMatrix j i = L.linkingMatrix i j := by
    simp only [SpatialFramedLink.linkingMatrix, dif_neg hne, dif_neg hne.symm]
    exact linkingNumber_comm _
  constructor
  · have e := h.crossingLabelSum_eq (G := fun x y => if x = j ∧ y = j then (1 : ℤ) else 0)
      (fun x y => by simp [and_comm]) id
    simp only [hsum] at e
    simpa [crossingLabelSum, labelBelow, left, right, hne, hne.symm] using e.symm
  · have e := h.crossingLabelSum_eq (G := fun x y => if x = y then (0 : ℤ) else 1)
      (fun x y => by simp [eq_comm]) id
    simp only [hsum] at e
    simp [crossingLabelSum, labelBelow, left, right, hne, hne.symm, hsymm] at e
    omega

end BraidGroup

namespace CartanDatum

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}

/-- A strong Kirby colour on a curled unknot gives the clasp with a root colour the value of the
curl times the quantum dimension, the twists put right. -/
theorem IsStrongKirbyColour.sum_clasp {Ω : Colour I ℂ} (hΩ : D.IsStrongKirbyColour ζ Ω)
    {κ : I → ℕ} (hκ : (fun i => (κ i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom) (ε : ℤˣ)
    {H : (I → ℕ) → ℂ}
    (hH : ∀ μ ∈ Ω.support, IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
      (fun j : Fin 2 => WeylModule D (D.quantumParameter ζ) (![κ, μ] j))
      (σ (n := 2) 0 ^ (2 * (ε : ℤ))) id (H μ))
    {u : ℂ} (hu : D.IsColourValue ζ (σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
      (fun _ : Unit => Ω) u) :
    ∑ μ ∈ Ω.support, Ω μ * ((D.rMatrixRoot ζ ^ weylTwistExponent D μ : ℂˣ) : ℂ) ^ (ε : ℤ) * H μ =
      u * (((D.rMatrixRoot ζ ^ weylTwistExponent D κ : ℂˣ) : ℂ) ^ (-(ε : ℤ)) *
        D.weylQuantumDimension (D.quantumParameter ζ) κ) := by
  classical
  obtain ⟨o, ho, ho', hclasp⟩ : ∃ o : Bool, σ (n := 2) 0 ^ (ε : ℤ) = ofWord [((0 : Fin 1), o)] ∧
      (if o then (1 : ℤ) else -1) = ε ∧
      σ (n := 2) 0 ^ (2 * (ε : ℤ)) = lettersValue 2 [(0, o), (0, o)] := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨true, by simp [ofWord], rfl, by simp [lettersValue, letterElement, natGen_of_lt, sq]⟩,
      ⟨false, by simp [ofWord], rfl, by simp [lettersValue, letterElement, natGen_of_lt, sq]⟩]
  set w : BraidWord 3 := [((1 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), o)] with hw
  have hwv : ofWord w = inclusion (Nat.le_succ 2) (σ (n := 2) 0 ^ (ε : ℤ)) := by
    rw [ho, hw]
    cases o <;> simp [ofWord, inclusion_σ]
  have hperm : toPerm (ofWord w) = Equiv.swap (0 : Fin 3) 1 := by
    rw [hw]
    cases o <;> simp [ofWord] <;> decide
  let c₀ : Fin w.length := ⟨0, by simp [hw]⟩
  have hne : w.componentAt (topOf w c₀ (left (w.get c₀).1)) ≠
      w.componentAt (topOf w c₀ (right (w.get c₀).1)) := fun h => by
    have h' := (w.componentAt_eq_iff _ _).1 h
    have := apply_eq_of_sameCycle (f := fun q : Fin 3 => decide (q = 2))
      (fun q => by rw [hperm]; fin_cases q <;> decide) h'
    revert this
    simp [hw, c₀, topOf, left, right, ofWord]
  obtain ⟨F, B, τ, i, j, p, r, hs, W, f, hbb, hf, hc, hfn, hB⟩ :=
    exists_drawn_orientedSlide w c₀ rfl hne
      (fun q => if q = 2 then 0 else (ε : ℤ))
      (fun q => by rw [hperm]; fin_cases q <;> simp; decide)
  have hcl : (ofWord w).IsLabelledClosure (F.toLink.blackboard W.generic.immersed) f :=
    ⟨w, rfl, F.toLink, W.generic, W.strand, Equiv.refl _, W.toVisits.isProjectionVia,
      hf, SpatialFramedLink.isIsotopicVia_refl _⟩
  obtain ⟨-, -, hfi, hfj⟩ := hs.crossing_labels W hf hc
  have hfi' : f 2 = i := by simpa [hw, c₀, topOf, right, ofWord] using hfi
  have hfj' : f 1 = j := by simpa [hw, c₀, topOf, left, ofWord] using hfj
  have hf01 : f 0 = j := by
    rw [← hfj']
    exact (hcl.apply_eq_iff 0 1).2 ⟨1, by rw [zpow_one, hperm]; simp⟩
  have hff : f = ![j, j, i] := funext fun q => by
    fin_cases q
    exacts [hf01, hfj', hfi']
  have hij : ∀ k, k = i ∨ k = j := fun k => by
    obtain ⟨q, rfl⟩ := hcl.surjective k
    rw [hff]
    fin_cases q <;> simp
  have hdiag : ∀ (G : SpatialFramedLink) k, G.linkingMatrix k k = G.framingNumber k :=
    fun G k => dif_pos rfl
  -- the split link
  have hAi : F.linkingMatrix i i = 0 := by
    rw [hdiag, ← hfi', hfn 2 (by rw [hfi']; exact hs.ne)]
    simp
  obtain ⟨hjj, hij0⟩ := linkingMatrix_of_slidTwist
    (L := F.toLink.blackboard W.generic.immersed) hs.ne hij (hff ▸ hcl)
  have hAj : F.linkingMatrix j j = (ε : ℤ) := by
    rw [hdiag, SpatialFramedLink.framingNumber_eq_of_areFramingsHomotopic (G := F.toLink)
      (hw := fun k => (F.toLink.blackboard W.generic.immersed).isFraming k) hbb, ← ho']
    exact (hdiag (F.toLink.blackboard W.generic.immersed) j).symm.trans hjj
  have hAij : F.linkingMatrix i j = 0 := by
    refine Eq.trans ?_ hij0
    exact (dif_neg hs.ne).trans (dif_neg hs.ne).symm
  -- the slide
  obtain ⟨ε', hε'⟩ := hB.exists
  obtain ⟨κ', B', e, hband, hdir, hiso⟩ := hε'.exists
  have hslide : F.IsOrientedBandSlide B' e i j := ⟨ε', _, hband, hdir⟩
  obtain ⟨C, c, g, φ, hφ, hc1, hc2, hC, χ, -, -, -, hχ⟩ :=
    hs.exists_componentEquiv_blockCable_of_isOrientedSlideAt hbb W hf hc hB
  obtain ⟨k, hk⟩ : ∃ k, (c : ℕ) = k := ⟨_, rfl⟩
  rw [hk] at hc1 hc2 hC
  replace hC : IsLabelledClosure (lettersValue (∑ q, if f q = j then 2 else 1)
      ((blockLetters w fun q => if f q = j then 2 else 1).eraseIdx k)) C g := by
    rw [← ofWord_toWord fun x hx =>
        add_two_le_of_mem_blockLetters (List.mem_of_mem_eraseIdx hx),
      toWord_eraseIdx fun _ => add_two_le_of_mem_blockLetters]
    exact hC
  have hss : (fun q => if f q = j then 2 else 1) = ![2, 2, 1] := funext fun q => by
    rw [hff]
    fin_cases q <;> simp [hs.ne]
  have hk2 : k < 2 := by
    have : w.take c₀ = [] := List.take_zero ..
    rw [this] at hc2
    simpa [blockLetters] using hc2
  have key : ∀ s : Fin 3 → ℕ, s = ![2, 2, 1] → ∀ g : Fin (∑ q, s q) → Fin C.numComponents,
      IsLabelledClosure (lettersValue (∑ q, s q) ((blockLetters w s).eraseIdx k)) C g →
      ∃ g' : Fin 5 → Fin C.numComponents,
        IsLabelledClosure (lettersValue 5 ((blockLetters w ![2, 2, 1]).eraseIdx k)) C g' := by
    rintro _ rfl g h
    exact ⟨g, h⟩
  obtain ⟨g, hC⟩ := key _ hss g hC
  obtain ⟨ψ, hψ, hcl'⟩ := SpatialFramedLink.exists_isLabelledClosure_reframed
    (hχ.trans hiso) hC
  set π := (χ.symm.trans τ).trans (τ.symm.trans e)
  let ext : ℕ → Fin B'.numComponents := fun q => if hq : q < 5 then π (g ⟨q, hq⟩) else e i
  have hext : ∀ q : Fin 5, ext q = π (g q) := fun q => dif_pos q.isLt
  obtain ⟨hmove, hlab⟩ := labelEquiv_slidTwist o hk2 (g := ext) fun q _ hq => by
    show ext (strandPerm 5 _ q) = ext q
    rw [strandPerm_apply _ hq, hext]
    refine Eq.trans ?_ (hext ⟨q, hq⟩).symm
    exact (hcl'.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  -- the labels of the clasp
  have hmem : ∀ x, x = ext 0 ∨ x = ext 1 := fun x => by
    obtain ⟨q, rfl⟩ := hcl'.surjective x
    rw [Function.comp_apply, ← hext]
    exact hlab q q.isLt
  have hij' : e i ≠ e j := e.injective.ne hs.ne
  obtain ⟨h₂, hh₂, hlast⟩ : ∃ h₂ : ℕ → Fin B'.numComponents, (∀ q : Fin 2, h₂ q = ![e i, e j] q) ∧
      LabelEquiv 0 ((⟨5, lettersValue 5 ((blockLetters w ![2, 2, 1]).eraseIdx k)⟩ :
        Σ n, BraidGroup n), ext) (⟨2, σ (n := 2) 0 ^ (2 * (ε : ℤ))⟩, h₂) := by
    rw [hclasp]
    rcases hmem (e i) with h₀ | h₁
    · refine ⟨ext, fun q => ?_, hmove⟩
      fin_cases q
      · exact h₀.symm
      · rcases hmem (e j) with h | h
        · exact absurd (h₀.trans h.symm) hij'
        · exact h.symm
    · refine ⟨fun q => if q = 0 then e i else e j, fun q => by fin_cases q <;> simp,
        hmove.trans (labelEquiv_clasp_swap o _ _ ?_ h₁.symm)⟩
      rcases hmem (e j) with h | h
      · exact h.symm
      · exact absurd (h₁.trans h.symm) hij'
  exact hΩ.sum_clasp_of_slide hslide hij ε ε hAi hAj hAij
    (φ := fun k => blackboardField (F.curve k))
    (hwv ▸ hff ▸ hcl) hcl' hext hh₂ hlast hκ hH hu

end CartanDatum

end Canon

end
