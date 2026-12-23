/-
The turning of a bijection of the low blocks along the rim of a triangle.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Blocks
import Canon.Lemmas.Topology.LogChange
import Canon.Lemmas.Jordan.Arc

/-!
# Turnings along rims

A map of the cells shared by the block of a triangle and those of its proper faces, which keeps
the subpolyhedra apart, gives a function on the rim times the part around, with zeros over the
centre alone.  Its number of turns on a parallel of the rim is the turning of the map at the
triangle.

## Main definitions

* `HandleCalculus.rimValue`, `HandleCalculus.rimTurning`.

## Main results

* `HandleCalculus.exists_face_of_mem_lowRim`: the rim is covered by the arcs of the proper faces.
* `HandleCalculus.splitMap_snd_eq_iff`: the points of the subpolyhedron in a maximal block.
* `HandleCalculus.rimValue_spec`: continuity and zeros.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet fullSet isCompact_of_isCompactPolyhedron)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'}
  (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
  (σ : Finset E) (σ' : Finset F) (ν : F → ℂ) (H : E → F)

/-- A function of the part around the image face, at the image of a point of the split block. -/
def rimValue (q : E × E) : ℂ :=
  ν (splitMap σ' hc₁' (H (invFunOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ}) q))).2

/-- The number of turns of that function on a parallel of the rim. -/
def rimTurning (γ : ℝ → E) (p : E) : ℤ :=
  Complex.logTurns fun t : unitInterval ↦ rimValue hc₁ hc₁' σ σ' ν H (γ t, p)

variable {σ σ'} [FiniteDimensional ℝ E] (hσ : σ ∈ K.faces)
include hσ

/-- A point of the split block is found back. -/
theorem invFunOn_splitMap {x : E} (hx : x ∈ dualCell (derived K c hc) c₁ {c σ}) :
    invFunOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ}) (splitMap σ hc₁ x) = x := by
  have h : InjOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ}) := by
    rw [dualCell_eq_splitChains hσ]
    exact (bijOn_splitMap hσ subset_rfl subset_rfl).injOn
  exact h.leftInvOn_invFunOn hx

/-- The point of the block over a point of an arc and a point around lies in the shared cell. -/
theorem invFunOn_mem_junction {τ : Finset E} (hτ : τ ∈ K.faces) (hτσ : τ ⊆ σ) {a q : E}
    (ha : a ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r})
    (hq : q ∈ chainSet (derived K c hc) c₁ (upChains K c σ)) :
    invFunOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ}) (a, q) ∈
        dualCell (derived K c hc) c₁ {c σ, c τ} ∧
      splitMap σ hc₁ (invFunOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ}) (a, q)) =
        (a, q) := by
  obtain ⟨x, hx, hxe⟩ := (bijOn_splitMap (hc₁ := hc₁) hσ (sep_subset _ _) subset_rfl).surjOn
    (show (a, q) ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} ×ˢ
      chainSet (derived K c hc) c₁ (upChains K c σ) from ⟨ha, hq⟩)
  rw [← dualCell_pair_of_subset hσ hτ hτσ] at hx
  have hxb := dualCell_anti (by simp : ({c σ} : Finset E) ⊆ {c σ, c τ}) hx
  rw [← hxe, invFunOn_splitMap hc₁ hσ hxb]
  exact ⟨hx, rfl⟩

/-- The first coordinate of a point of a shared cell is on the arc. -/
theorem splitMap_mem_arc {τ : Finset E} (hτ : τ ∈ K.faces) (hτσ : τ ⊆ σ) {x : E}
    (hx : x ∈ dualCell (derived K c hc) c₁ {c σ, c τ}) :
    (splitMap σ hc₁ x).1 ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} ∧
      (splitMap σ hc₁ x).2 ∈ chainSet (derived K c hc) c₁ (upChains K c σ) := by
  rw [dualCell_pair_of_subset hσ hτ hτσ] at hx
  exact (bijOn_splitMap hσ (sep_subset _ _) subset_rfl).mapsTo hx

include hc₁ in
omit [FiniteDimensional ℝ E] in
/-- The rim is covered by the arcs of the proper faces. -/
theorem exists_face_of_mem_lowRim {a : E}
    (ha : a ∈ chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})) :
    ∃ τ ∈ K.faces, τ ⊂ σ ∧ a ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} := by
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ ha
  have hne : C.Nonempty := Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero)
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  obtain ⟨⟨hσm, hlow⟩, hm1⟩ := hCS hm
  obtain ⟨z, hz, hzσ⟩ := (ne_singleton_iff hσm).1 hm1
  obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ (hC.1 m hm) hσm hz
  refine ⟨τ, hτ, (hlow τ hτ hz).ssubset_of_ne fun h ↦ hzσ (h ▸ rfl), ?_⟩
  refine sum_smul_mem_chainSet (h := fun r ↦ r) (S := {r ∈ lowChains K c σ | c τ ∈ r})
    (by rwa [Finset.image_id']) (fun r hr ↦ ⟨(hCS hr).1, ?_⟩) (fun r _ ↦ hl r) hl1
  exact ((hC.2 m hm r hr).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin r hr)).ge) hz

/-- In the block of a face that no larger face of the subpolyhedron contains, the subpolyhedron is
where the part around is the centre. -/
theorem splitMap_snd_eq_iff {X : Set E} (hfull : fullSet K X = X) (hσX : (σ : Set E) ⊆ X)
    (hmax : ∀ τ ∈ K.faces, σ ⊆ τ → (τ : Set E) ⊆ X → τ = σ) {x : E}
    (hx : x ∈ dualCell (derived K c hc) c₁ {c σ}) :
    (splitMap σ hc₁ x).2 = c σ ↔ x ∈ X := by
  have h := bijOn_splitMap (hc₁ := hc₁) (SA := lowChains K c σ)
    (SB := {b ∈ upChains K c σ | ∀ τ ∈ K.faces, c τ ∈ b → ↑τ ⊆ X}) hσ subset_rfl (sep_subset _ _)
  rw [← fullSet_inter_dualCell hσ hc₁ hσX, chainSet_upChains_of_maximal hσ hc₁ hσX hmax,
    hfull] at h
  refine ⟨fun he ↦ ?_, fun hxX ↦ (h.mapsTo ⟨hxX, hx⟩).2⟩
  have hall : splitMap σ hc₁ x ∈ chainSet (derived K c hc) c₁ (lowChains K c σ) ×ˢ
      chainSet (derived K c hc) c₁ (upChains K c σ) :=
    (bijOn_splitMap hσ subset_rfl subset_rfl).mapsTo ((dualCell_eq_splitChains hσ).subset hx)
  obtain ⟨y, hy, hye⟩ := h.surjOn (show splitMap σ hc₁ x ∈
    chainSet (derived K c hc) c₁ (lowChains K c σ) ×ˢ {c σ} from ⟨hall.1, he⟩)
  rw [← invFunOn_splitMap hc₁ hσ hx, ← hye, invFunOn_splitMap hc₁ hσ hy.2]
  exact hy.1

/-- **The function on the rim times the part around** is continuous, and its zeros lie over the
centre. -/
theorem rimValue_spec [FiniteDimensional ℝ F] (hK : K.faces.Finite)
    (hK' : K'.faces.Finite) (hσ' : σ' ∈ K'.faces) {X : Set E} {X' : Set F}
    (hfull : fullSet K X = X) (hσX : (σ : Set E) ⊆ X)
    (hmax : ∀ τ ∈ K.faces, σ ⊆ τ → (τ : Set E) ⊆ X → τ = σ)
    (hfull' : fullSet K' X' = X') (hσX' : (σ' : Set F) ⊆ X')
    (hmax' : ∀ τ ∈ K'.faces, σ' ⊆ τ → (τ : Set F) ⊆ X' → τ = σ') {U : Set E}
    (hH : ContinuousOn H U)
    (hJ : ∀ τ ∈ K.faces, τ ⊂ σ → dualCell (derived K c hc) c₁ {c σ, c τ} ⊆ U ∧
      MapsTo H (dualCell (derived K c hc) c₁ {c σ, c τ})
        (dualCell (derived K' c' hc') c₁' {c' σ'}) ∧
      ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c τ}, H x ∈ X' → x ∈ X)
    (hν : ContinuousOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' σ')))
    (hν0 : ∀ z ∈ chainSet (derived K' c' hc') c₁' (upChains K' c' σ'), ν z = 0 → z = c' σ') :
    ContinuousOn (rimValue hc₁ hc₁' σ σ' ν H)
        (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) ×ˢ
          chainSet (derived K c hc) c₁ (upChains K c σ)) ∧
      ∀ q ∈ chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) ×ˢ
          chainSet (derived K c hc) c₁ (upChains K c σ),
        rimValue hc₁ hc₁' σ σ' ν H q = 0 → q.2 = c σ := by
  set T := derived K c hc
  set B := dualCell T c₁ {c σ}
  have hb := isPiecewiseAffineBijOn_splitMap_dualCell hσ hK hc₁
  have hBc : IsCompact B := isCompact_of_isCompactPolyhedron
    (isCompactPolyhedron_dualCell (finite_derived hK))
  have hinv : ContinuousOn (invFunOn (splitMap σ hc₁) B)
      (chainSet T c₁ (lowChains K c σ) ×ˢ chainSet T c₁ (upChains K c σ)) :=
    hb.bijOn.image_eq ▸ Jordan.continuousOn_invFunOn hBc hb.isPiecewiseAffineOn.1 hb.bijOn.injOn
  have hb' := isPiecewiseAffineBijOn_splitMap_dualCell hσ' hK' hc₁'
  have hpt : ∀ q ∈ chainSet T c₁ (lowChains K c σ \ {{c σ}}) ×ˢ chainSet T c₁ (upChains K c σ),
      invFunOn (splitMap σ hc₁) B q ∈ U ∧
        H (invFunOn (splitMap σ hc₁) B q) ∈ dualCell (derived K' c' hc') c₁' {c' σ'} ∧
        splitMap σ hc₁ (invFunOn (splitMap σ hc₁) B q) = q ∧
        (H (invFunOn (splitMap σ hc₁) B q) ∈ X' → invFunOn (splitMap σ hc₁) B q ∈ X) ∧
        invFunOn (splitMap σ hc₁) B q ∈ B := by
    rintro ⟨a, q⟩ ⟨ha, hq⟩
    obtain ⟨τ, hτ, hτσ, haτ⟩ := exists_face_of_mem_lowRim hc₁ hσ ha
    obtain ⟨hx, hxe⟩ := invFunOn_mem_junction hc₁ hσ hτ hτσ.le haτ hq
    obtain ⟨hU, hmaps, hX⟩ := hJ τ hτ hτσ
    exact ⟨hU hx, hmaps hx, hxe, hX _ hx, dualCell_anti (by simp) hx⟩
  constructor
  · have h₁ := hH.comp (hinv.mono (prod_mono_left (chainSet_mono sdiff_subset)))
      fun q hq ↦ (hpt q hq).1
    exact hν.comp (continuous_snd.comp_continuousOn
      (hb'.isPiecewiseAffineOn.1.comp h₁ fun q hq ↦ (hpt q hq).2.1))
      fun q hq ↦ (hb'.bijOn.mapsTo (hpt q hq).2.1).2
  · intro q hq h0
    obtain ⟨-, hH', hxe, hX, hxB⟩ := hpt q hq
    have := (splitMap_snd_eq_iff hc₁' hσ' hfull' hσX' hmax' hH').1
      (hν0 _ (hb'.bijOn.mapsTo hH').2 h0)
    rw [← hxe]
    exact (splitMap_snd_eq_iff hc₁ hσ hfull hσX hmax hxB).2 (hX this)

end HandleCalculus
