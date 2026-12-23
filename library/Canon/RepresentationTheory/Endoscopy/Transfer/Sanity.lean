import Canon.RepresentationTheory.Endoscopy.Transfer
import Canon.RepresentationTheory.Smooth.Parahoric.Sanity
import Mathlib.Analysis.Complex.Convex
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Separation.Lemmas

noncomputable section

namespace Endoscopy.TransferSanity

open Endoscopy LanglandsShelstadDatum HopfAlgebra

/-- A trivial subgroup is connected. -/
theorem connectedSpace_bot : ConnectedSpace (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) :=
  { isPreconnected_univ := Set.subsingleton_univ.isPreconnected, toNonempty := inferInstance }

/-- `1_K(1) = 1` for a subgroup `K`. -/
theorem indicator_one_one {G : Type*} [Group G] (K : Subgroup G) :
    (K : Set G).indicator (1 : G → ℂ) 1 = 1 :=
  Set.indicator_of_mem K.one_mem _

/-- `μ₄`, written additively as `ZMod 4`, discrete. -/
abbrev T4 : Type := Multiplicative (ZMod 4)

instance : IsTopologicalGroup T4 where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- `μ₂ ⊂ μ₄`, the role of `Z(Ĝ)`. -/
def Z4 : Subgroup T4 := (powMonoidHom 2 : T4 →* T4).ker

theorem mem_Z4 (x : T4) : x ∈ Z4 ↔ x ^ 2 = 1 := MonoidHom.mem_ker

/-- Every automorphism of `μ₄` fixes its element of order `2`. -/
theorem aut_two (σ : MulAut T4) : σ (Multiplicative.ofAdd 2) = Multiplicative.ofAdd 2 := by
  have h1 : σ (.ofAdd 2) * σ (.ofAdd 2) = 1 := by
    rw [← map_mul]; exact σ.map_eq_one_iff.mpr (by decide)
  have h2 : σ (.ofAdd 2) ≠ 1 := fun h => absurd (σ.map_eq_one_iff.mp h) (by decide)
  obtain ⟨y, hy⟩ : ∃ y : ZMod 4, Multiplicative.ofAdd y = σ (.ofAdd 2) := ⟨_, rfl⟩
  rw [← hy] at h1 h2 ⊢
  clear hy
  revert y; decide

section Datum

variable {W : Type} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat} {ι : Type}
  {D : ι → Subgroup W}

variable (D) in
/-- The trivial datum `(G, ᴸG, 1, id)`, for connected `Ĝ`. -/
def trivialDatum [ConnectedSpace Ghat] (hρ : IsOpen (ρG.ker : Set W)) [h : ρG.ker.FiniteIndex] :
    LanglandsShelstadDatum ρG D where
  Hhat := Ghat
  ρH := ρG
  isOpen_ker := hρ
  finiteIndex_ker := h
  φ := ρG
  outer_eq _ := ⟨1, fun _ => by simp⟩
  s := 1
  isSemisimple_s := by
    simp only [OneMemClass.coe_one, Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  η := MonoidHom.id Ghat
  isEmbedding_η := Topology.IsEmbedding.id
  ξ := ⟨MonoidHom.id _, fun _ => rfl, fun _ => rfl, continuous_fst.prodMk continuous_snd⟩
  range_eq := by
    have : (Subgroup.centralizer {(1 : Ghat)} : Set Ghat) = Set.univ :=
      Set.eq_univ_of_forall fun g => Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
    rw [this, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.eq_univ_of_forall fun g => ⟨g, rfl⟩
  exists_cocycle := ⟨fun _ => 1, fun _ => Subgroup.one_mem _, fun _ => by simp,
    fun _ => ⟨1, Subgroup.one_mem _, fun _ _ => by simp⟩⟩

/-- Degenerate: the trivial datum `(G, ᴸG, 1, id)` for `Ĝ = 1 ≤ GL_1(ℂ)`, `W = Unit`. -/
theorem nonempty_datum_bot : Nonempty (LanglandsShelstadDatum (W := Unit)
    (1 : Unit →* MulAut (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ))) fun _ : Unit => ⊤) :=
  haveI := connectedSpace_bot; ⟨trivialDatum _ (isOpen_discrete _)⟩

variable (D) in
/-- `(G, ᴸG, 1, id)` is an endoscopic datum for `G`, for every connected `Ĝ`, every `W`
with its `L`-action `ρG` through a finite quotient and every family of places `D`. -/
theorem nonempty_langlandsShelstadDatum [ConnectedSpace Ghat] (hρ : IsOpen (ρG.ker : Set W))
    [ρG.ker.FiniteIndex] : Nonempty (LanglandsShelstadDatum ρG D) := ⟨trivialDatum D hρ⟩

/-- The unipotent `u = [[1, 1], [0, 1]] ∈ GL_2(ℂ)`. -/
def unipotent : (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) :=
  ⟨⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩, Subgroup.mem_top _⟩

theorem not_isSemisimple_unipotent :
    ¬ Module.End.IsSemisimple (Matrix.toLin' (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro h
  have hN : Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.toLin' !![1, 1; 0, 1] - algebraMap ℂ (Module.End ℂ (Fin 2 → ℂ)) 1 := by
    rw [map_one, Module.End.one_eq_id, ← Matrix.toLin'_one, ← map_sub, Matrix.one_fin_two]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hs : Module.End.IsSemisimple
      (Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [hN]; exact Module.End.isSemisimple_sub_algebraMap_iff.mpr h
  have hNN : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hn : IsNilpotent (Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) :=
    ⟨2, by rw [pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hNN, map_zero]⟩
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hn hs
  have := congrFun (congrFun (Matrix.toLin'.map_eq_zero_iff.mp h0) 0) 1
  simp at this

/-- Non-instance: `s'` must be semisimple; no endoscopic datum of `GL_2` has `s' = u` unipotent. -/
theorem not_exists_datum_unipotent
    (ρ : W →* MulAut (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ))) :
    ¬ ∃ E : LanglandsShelstadDatum ρ D, E.s = unipotent := by
  rintro ⟨E, hE⟩
  have h := E.isSemisimple_s
  rw [hE] at h
  exact not_isSemisimple_unipotent h

/-- Where `W` acts continuously on `Ĝ`, it acts continuously on `Ĝ'` too, through the continuous
`ξ'`. -/
theorem continuous_φ (hρ : Continuous fun x : W × Ghat => ρG x.1 x.2)
    (E : LanglandsShelstadDatum ρG D) : Continuous fun x : W × E.Hhat => E.φ x.1 x.2 := by
  let c : W → Ghat := fun w => (E.ξ.toHom ⟨1, w⟩).left
  have hc : Continuous c :=
    continuous_fst.comp (E.ξ.continuous_toHom.comp (Continuous.prodMk_right 1))
  have key : ∀ w h, E.η (E.φ w h) = c w * ρG w (E.η h) * (c w)⁻¹ := fun w h => by
    have h1 : (⟨1, w⟩ : E.Hhat ⋊[E.φ] W) * .inl h = .inl (E.φ w h) * ⟨1, w⟩ :=
      SemidirectProduct.ext (by simp) (by simp)
    have h2 := congrArg (fun x => (E.ξ.toHom x).left) h1
    simp only [map_mul, E.ξ.toHom_inl, SemidirectProduct.mul_left, E.ξ.right_toHom,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply] at h2
    rw [eq_mul_inv_iff_mul_eq]
    exact h2.symm
  rw [E.isEmbedding_η.continuous_iff]
  refine (((hc.comp continuous_fst).mul (hρ.comp (continuous_fst.prodMk
    (E.isEmbedding_η.continuous.comp continuous_snd)))).mul (hc.comp continuous_fst).inv).congr
      fun x => (key x.1 x.2).symm

/-- Non-instance: a discontinuous character `χ : W → {±1}` gives no endoscopic datum. If `w ∈ W`
acts on `Ĝ'` by `h ↦ h^{χ(w)}`, as for the norm-one tori of quadratic extensions inside `SL₂`, then
`χ` has an open kernel. -/
theorem isOpen_ker_of_φ_eq_zpow (hρ : Continuous fun x : W × Ghat => ρG x.1 x.2)
    (E : LanglandsShelstadDatum ρG D) (χ : W →* ℤˣ) (hχ : ∀ w h, E.φ w h = h ^ (χ w : ℤ))
    {h : E.Hhat} (hh : h⁻¹ ≠ h) : IsOpen (χ.ker : Set W) := by
  have := E.isEmbedding_η.t2Space
  have hk : (χ.ker : Set W) = {w | E.φ w h = h⁻¹}ᶜ := by
    ext w
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_compl_iff, Set.mem_ofPred_eq, hχ]
    rcases Int.units_eq_one_or (χ w) with h1 | h1 <;> simp [h1, hh.symm]
  rw [hk, isOpen_compl_iff]
  exact isClosed_eq ((continuous_φ hρ E).comp (Continuous.prodMk_left h)) continuous_const

/-- A datum is isomorphic to itself by the identity of `Ĝ'` and `g = 1`. -/
theorem isIsoVia_refl (E : LanglandsShelstadDatum ρG D) : E.IsIsoVia E (MulEquiv.refl _) 1 :=
  ⟨fun _ => rfl, fun _ => by simp, 1, Subgroup.one_mem _, 1,
    mem_connectedComponentIn (Subgroup.one_mem _), by simp⟩

/-- Along an isomorphism `(β, g)`, `x ↦ g⁻¹ x g` maps `Z(ξ'₂)` into `Z(ξ'₁)`. -/
theorem conj_mem_centralizerξ {E₁ E₂ : LanglandsShelstadDatum ρG D}
    {β : E₂.Hhat ⋊[E₂.φ] W ≃* E₁.Hhat ⋊[E₁.φ] W} {g : Ghat}
    (hξ : ∀ x, E₁.ξ.toHom (β x) = .inl g⁻¹ * E₂.ξ.toHom x * .inl g) {x : Ghat}
    (hx : x ∈ E₂.centralizerξ) : g⁻¹ * x * g ∈ E₁.centralizerξ := by
  refine Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_iff.mpr ?_)
  rintro _ ⟨y, rfl⟩
  have hc := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp hx) _ ⟨β.symm y, rfl⟩
  rw [← β.apply_symm_apply y, hξ]
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc _ (SemidirectProduct.inl x), hc, mul_assoc]

/-- Along an isomorphism `(β, g)`, `x ↦ g⁻¹ x⁻¹ g` maps `Z(ξ'₂)°` into `Z(ξ'₁)°`. -/
theorem conj_inv_mem_connectedComponentIn {E₁ E₂ : LanglandsShelstadDatum ρG D}
    {β : E₂.Hhat ⋊[E₂.φ] W ≃* E₁.Hhat ⋊[E₁.φ] W} {g : Ghat}
    (hξ : ∀ x, E₁.ξ.toHom (β x) = .inl g⁻¹ * E₂.ξ.toHom x * .inl g) {x : Ghat}
    (hx : x ∈ connectedComponentIn (E₂.centralizerξ : Set Ghat) 1) :
    g⁻¹ * x⁻¹ * g ∈ connectedComponentIn (E₁.centralizerξ : Set Ghat) 1 := by
  let c : Ghat → Ghat := fun y => g⁻¹ * y⁻¹ * g
  have hcont : Continuous c := (continuous_const.mul continuous_inv).mul continuous_const
  have hpre : IsPreconnected (c '' connectedComponentIn (E₂.centralizerξ : Set Ghat) 1) :=
    isPreconnected_connectedComponentIn.image c hcont.continuousOn
  have h1 : (1 : Ghat) ∈ c '' connectedComponentIn (E₂.centralizerξ : Set Ghat) 1 :=
    ⟨1, mem_connectedComponentIn (Subgroup.one_mem _), by simp [c]⟩
  have hsub : c '' connectedComponentIn (E₂.centralizerξ : Set Ghat) 1 ⊆ E₁.centralizerξ := by
    rintro _ ⟨y, hy, rfl⟩
    exact conj_mem_centralizerξ hξ (inv_mem (connectedComponentIn_subset _ _ hy))
  exact hpre.subset_connectedComponentIn h1 hsub ⟨x, hx, rfl⟩

/-- Characterisation: `≅` is symmetric, via `(β⁻¹, g⁻¹)`, `z₁ ↦ z₁⁻¹`, `z₂ ↦ g⁻¹ z₂⁻¹ g`
(`z` inside the conjugation; with `z` outside, `g z₂⁻¹ g⁻¹` would be needed in `Z(ξ'₁)°`). -/
theorem iso_symm {E₁ E₂ : LanglandsShelstadDatum ρG D} (h : E₁.Iso E₂) : E₂.Iso E₁ := by
  obtain ⟨β, g, hβ, hξ, z₁, hz₁, z₂, hz₂, hs⟩ := h
  refine ⟨β.symm, g⁻¹, fun x => by simpa using (hβ (β.symm x)).symm, fun x => ?_, z₁⁻¹,
    inv_mem hz₁, g⁻¹ * z₂⁻¹ * g, conj_inv_mem_connectedComponentIn hξ hz₂, ?_⟩
  · have h := hξ (β.symm x)
    rw [β.apply_symm_apply] at h
    rw [h]
    simp [mul_assoc]
  · have hc := Subgroup.mem_center_iff.mp (inv_mem hz₁)
    rw [hs]
    simp only [inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    rw [← mul_assoc g, hc g, mul_assoc, mul_inv_cancel_left, ← mul_assoc z₂, hc z₂, mul_assoc,
      mul_inv_cancel, mul_one, mul_inv_cancel, mul_one]

/-- `≅` is reflexive. -/
theorem iso_refl (E : LanglandsShelstadDatum ρG D) : E.Iso E := ⟨_, _, isIsoVia_refl E⟩

/-- The identity lies in `Aut_G(G')`. -/
theorem refl_mem_autSet (E : LanglandsShelstadDatum ρG D) : MulEquiv.refl _ ∈ E.autSet :=
  ⟨1, isIsoVia_refl E⟩

/-- Characterisation: `s'₁` need only agree with `g⁻¹ s'₂ g` up to a central `z`. -/
theorem isIsoVia_of_central (E₁ E₂ : LanglandsShelstadDatum ρG D)
    (β : E₂.Hhat ⋊[E₂.φ] W ≃* E₁.Hhat ⋊[E₁.φ] W) (g z : Ghat) (hβ : ∀ x, (β x).right = x.right)
    (hξ : ∀ x, E₁.ξ.toHom (β x) = .inl g⁻¹ * E₂.ξ.toHom x * .inl g)
    (hz : z ∈ Subgroup.center Ghat) (hs : E₁.s = g⁻¹ * E₂.s * g * z) : E₁.IsIsoVia E₂ β g :=
  ⟨hβ, hξ, z, hz, 1, mem_connectedComponentIn (Subgroup.one_mem _), by
    rw [hs, mul_one]; simp only [mul_assoc, Subgroup.mem_center_iff.mp hz g]⟩

variable (D) in
/-- Agreement: for the trivial datum, `Z(ξ') = Cent(ᴸG, Ĝ)` lies in `Subgroup.centralizer univ`. -/
theorem trivialDatum_centralizerξ_le [ConnectedSpace Ghat] (hρ : IsOpen (ρG.ker : Set W))
    [ρG.ker.FiniteIndex] :
    (trivialDatum D hρ).centralizerξ ≤ Subgroup.centralizer Set.univ := fun _ hg =>
  Subgroup.mem_centralizer_iff.mpr fun h _ => by
    have := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp hg) (SemidirectProduct.inl h)
      ⟨SemidirectProduct.inl h, rfl⟩
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply] using
      congrArg SemidirectProduct.left this

variable (D) in
/-- The trivial datum is elliptic, for every `G` (fails for `Z(ξ')° = 1` when `Z(Ĝ)`
has a torus, e.g. `GL_n`). -/
theorem trivialDatum_isElliptic [ConnectedSpace Ghat] (hρ : IsOpen (ρG.ker : Set W))
    [ρG.ker.FiniteIndex] : (trivialDatum D hρ).IsElliptic :=
  fun _ hg => Subgroup.mem_center_iff.mpr fun h => Subgroup.mem_centralizer_iff.mp
    (trivialDatum_centralizerξ_le D hρ (connectedComponentIn_subset _ _ hg)) h (Set.mem_univ h)

/-- Degenerate: for a torus `G` (`Ĝ` commutative) every endoscopic datum is elliptic. -/
theorem isElliptic_of_comm (hc : ∀ a b : Ghat, a * b = b * a) (E : LanglandsShelstadDatum ρG D) :
    E.IsElliptic :=
  fun g _ => Subgroup.mem_center_iff.mpr fun h => hc h g

variable (D) in
/-- The trivial datum gives an element of `E_ell(G)`. -/
theorem nonempty_ellipticEndoscopicData [ConnectedSpace Ghat] (hρ : IsOpen (ρG.ker : Set W))
    [ρG.ker.FiniteIndex] : Nonempty (EllipticEndoscopicData ρG D) :=
  ⟨Quot.mk _ ⟨trivialDatum D hρ, trivialDatum_isElliptic D hρ⟩⟩

/-- Agreement: the class of the identity lies in `Out_G(G')`, an image under `QuotientGroup.mk`. -/
theorem refl_mem_outSet (E : LanglandsShelstadDatum ρG D) :
    QuotientGroup.mk (MulEquiv.refl _) ∈ E.outSet :=
  ⟨_, refl_mem_autSet E, rfl⟩

end Datum

section TorusDatum

/-- `Ĝ = GL₂(ℂ)`, as the top subgroup of itself. -/
abbrev GL2hat : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) := ⊤

/-- `diag(1, -1)` squares to `1`. -/
theorem diag_one_neg_one_mul_self :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

/-- `s' = diag(1, -1) ∈ GL₂(ℂ)`. -/
def sDiag : GL2hat :=
  ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1], diag_one_neg_one_mul_self, diag_one_neg_one_mul_self⟩,
    Subgroup.mem_top _⟩

/-- `Ĝ' = Cent(s', GL₂(ℂ))`, the diagonal torus. -/
abbrev torusHat : Subgroup GL2hat := Subgroup.centralizer {sDiag}

theorem isSemisimple_sDiag : Module.End.IsSemisimple (Matrix.toLin'
    ((sDiag : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ 2 - Polynomial.C 1)
    (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree ?_
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  rw [pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
  change Matrix.toLin' (!![1, 0; 0, -1] * !![1, 0; 0, -1]) - 1 = 0
  rw [diag_one_neg_one_mul_self, Matrix.toLin'_one, Module.End.one_eq_id, sub_self]

/-- `(a, b) ↦ diag(a, b)`, `ℂˣ × ℂˣ → GL₂(ℂ)`. -/
def diagUnit (p : ℂˣ × ℂˣ) : GL2hat :=
  ⟨⟨!![(p.1 : ℂ), 0; 0, p.2], !![((p.1⁻¹ : ℂˣ) : ℂ), 0; 0, (p.2⁻¹ : ℂˣ)],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp⟩, Subgroup.mem_top _⟩

theorem continuous_diagUnit : Continuous diagUnit := by
  refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := simp)
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := simp)

/-- The centraliser of `diag(1, -1)` is the diagonal torus. -/
theorem torusHat_eq_range : (torusHat : Set GL2hat) = Set.range diagUnit := by
  ext g
  simp only [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Set.mem_range]
  constructor
  · intro hg
    have hm := congrArg (fun x : GL2hat => ((x : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) hg
    simp only [Subgroup.coe_mul, Units.val_mul] at hm
    change _ * !![1, 0; 0, -1] = !![1, 0; 0, -1] * _ at hm
    rw [Matrix.eta_fin_two (((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)), Matrix.mul_fin_two, Matrix.mul_fin_two] at hm
    have h01 := congrFun (congrFun hm 0) 1
    have h10 := congrFun (congrFun hm 1) 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h01 h10
    replace h01 : ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
      by linear_combination (-1 / 2 : ℂ) * h01
    replace h10 : ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      by linear_combination (1 / 2 : ℂ) * h10
    have hinv := congrArg (fun x : GL2hat => ((x : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) (mul_inv_cancel g)
    simp only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, OneMemClass.coe_one,
      Units.val_one] at hinv
    have h00 := congrFun (congrFun hinv 0) 0
    have h11 := congrFun (congrFun hinv 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at h00 h11
    refine ⟨(Units.mk0 _ (left_ne_zero_of_mul_eq_one h00),
      Units.mk0 _ (left_ne_zero_of_mul_eq_one h11)), ?_⟩
    refine Subtype.ext (Units.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagUnit, h01, h10]
  · rintro ⟨p, rfl⟩
    refine Subtype.ext (Units.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagUnit, sDiag, Matrix.mul_apply, Fin.sum_univ_two]

/-- The diagonal torus is connected, being the image of `ℂˣ × ℂˣ`. -/
theorem isPreconnected_torusHat : IsPreconnected (torusHat : Set GL2hat) := by
  rw [torusHat_eq_range]; exact isPreconnected_range continuous_diagUnit

variable (W : Type*) [Group W] [TopologicalSpace W] {ι : Type*} (D : ι → Subgroup W)

/-- The `L`-embedding `ξ' : Ĝ' × W ↪ Ĝ × W`, the inclusion `η` times `id_W`. -/
def torusξ : LMorphism (1 : W →* MulAut torusHat) (1 : W →* MulAut GL2hat) torusHat.subtype where
  toHom := SemidirectProduct.map torusHat.subtype (MonoidHom.id W) fun _ => by ext; simp
  right_toHom _ := rfl
  toHom_inl _ := SemidirectProduct.map_inl _ _ _ _
  continuous_toHom := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

/-- The standard example: the endoscopic datum `(T, ᴸT, diag(1, -1), ξ')` of the split `G = GL₂`
over any `W` and places `D` (`ρ_G = ρ' = φ = 1`, `ξ' = η × id_W`, `a = 1`), `G' = T` the split
maximal torus, `Ĝ' = Cent(diag(1, -1), GL₂(ℂ))` the diagonal torus;
Arthur, §27, (27.9), p. 199. -/
def torusDatumGL2 : LanglandsShelstadDatum (1 : W →* MulAut GL2hat) D where
  Hhat := torusHat
  ρH := 1
  isOpen_ker := by simp
  finiteIndex_ker := by rw [MonoidHom.ker_one]; infer_instance
  φ := 1
  outer_eq _ := ⟨1, fun _ => by simp⟩
  s := sDiag
  isSemisimple_s := isSemisimple_sDiag
  η := torusHat.subtype
  isEmbedding_η := Topology.IsEmbedding.subtypeVal
  ξ := torusξ W
  range_eq := by
    rw [MonoidHom.coe_range, Subgroup.coe_subtype, Subtype.range_coe,
      isPreconnected_torusHat.connectedComponentIn (Subgroup.one_mem _)]
  exists_cocycle := by
    refine ⟨fun _ => 1, fun _ => Subgroup.one_mem _, fun x => ?_,
      fun _ => ⟨1, Subgroup.one_mem _, fun _ _ => by simp⟩⟩
    have hx : (x.left : GL2hat) * sDiag = sDiag * x.left :=
      Subgroup.mem_centralizer_singleton_iff.mp x.left.2
    ext <;> simp [torusξ, hx]

/-- Diagonal matrices commute. -/
theorem diagUnit_mul_comm (p q : ℂˣ × ℂˣ) : diagUnit p * diagUnit q = diagUnit q * diagUnit p := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagUnit, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The diagonal torus `Ĝ'` is commutative. -/
theorem torusHat_mul_comm (a b : torusHat) : a * b = b * a := by
  obtain ⟨p, hp⟩ : (a : GL2hat) ∈ Set.range diagUnit := by rw [← torusHat_eq_range]; exact a.2
  obtain ⟨q, hq⟩ : (b : GL2hat) ∈ Set.range diagUnit := by rw [← torusHat_eq_range]; exact b.2
  exact Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hp, ← hq, diagUnit_mul_comm])

/-- `diag(1, -1)` is not central in `GL₂(ℂ)`: it does not commute with `[[1, 1], [0, 1]]`. -/
theorem sDiag_not_mem_center : sDiag ∉ Subgroup.center GL2hat := fun h => by
  have := congrArg (fun x : GL2hat => ((x : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) 0 1) (Subgroup.mem_center_iff.mp h unipotent)
  simp [unipotent, sDiag, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

/-- `Z(ξ')` contains the diagonal torus (which commutes with `ξ'(ᴸT) = T̂ × W`). -/
theorem torusHat_subset_centralizerξ :
    (torusHat : Set GL2hat) ⊆ (torusDatumGL2 W D).centralizerξ := fun x hx => by
  refine Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_iff.mpr ?_)
  rintro _ ⟨y, rfl⟩
  refine SemidirectProduct.ext ?_ (by simp)
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, MonoidHom.one_apply, MulAut.one_apply]
  exact congrArg Subtype.val (torusHat_mul_comm y.left ⟨x, hx⟩)

/-- Non-instance: the split-torus datum of `GL₂` is not elliptic, for every `W` and `D`: `Z(ξ')°`
contains the connected diagonal torus, hence the non-central `diag(1, -1)`; its image lies in
`ᴸT`, `T` a proper Levi. -/
theorem not_isElliptic_torusDatumGL2 : ¬ (torusDatumGL2 W D).IsElliptic := fun h =>
  sDiag_not_mem_center (h (isPreconnected_torusHat.subset_connectedComponentIn
    (Subgroup.one_mem torusHat) (torusHat_subset_centralizerξ W D)
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl)))

/-- Inversion on `ᴸT = T̂ × W`, an automorphism since `T̂` is commutative. -/
def torusInv : MulAut ((torusDatumGL2 W D).Hhat ⋊[(torusDatumGL2 W D).φ] W) where
  toFun x := ⟨x.left⁻¹, x.right⟩
  invFun x := ⟨x.left⁻¹, x.right⟩
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change (x.left * y.left)⁻¹ = x.left⁻¹ * y.left⁻¹
    rw [mul_inv_rev]; exact torusHat_mul_comm _ _

/-- `diag(2, 1) ∈ Ĝ'`. -/
def diagTwo : torusHat :=
  ⟨diagUnit (Units.mk0 2 two_ne_zero, 1), by
    rw [← SetLike.mem_coe, torusHat_eq_range]; exact ⟨_, rfl⟩⟩

/-- Non-instance: no `g ∈ GL₂(ℂ)` makes inversion a self-isomorphism of the torus datum:
`diag(2, 1)⁻¹ = g⁻¹ diag(2, 1) g` would give `det = 1/2 = 2`. -/
theorem not_isIsoVia_torusInv (g : GL2hat) :
    ¬ (torusDatumGL2 W D).IsIsoVia (torusDatumGL2 W D) (torusInv W D) g := by
  rintro ⟨-, hξ, -⟩
  have h := congrArg SemidirectProduct.left (hξ (SemidirectProduct.inl diagTwo))
  simp [torusInv, torusDatumGL2, torusξ] at h
  change ((diagTwo⁻¹ : torusHat) : GL2hat) = g⁻¹ * (diagTwo : GL2hat) * g at h
  let d : GL2hat →* ℂˣ := Matrix.GeneralLinearGroup.det.comp GL2hat.subtype
  have hd := congrArg d h
  rw [Subgroup.coe_inv, map_inv, map_mul, map_mul, map_inv, mul_comm _ (d g),
    mul_inv_cancel_left, inv_eq_iff_mul_eq_one] at hd
  have h2 := congrArg Units.val hd
  simp [d, diagTwo, diagUnit, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h2
  norm_num at h2

/-- Non-instance: inversion on the diagonal torus is not in `Aut_G(T)` (only the Weyl swap is). -/
theorem torusInv_not_mem_autSet : torusInv W D ∉ (torusDatumGL2 W D).autSet :=
  fun ⟨g, hg⟩ => not_isIsoVia_torusInv W D g hg

/-- `Int(Ĝ')` is trivial on `ᴸT`: `T̂` is commutative and acts trivially through `φ = 1`. -/
theorem conj_inl_torusDatumGL2 (h : (torusDatumGL2 W D).Hhat) :
    MulAut.conj (SemidirectProduct.inl h :
      (torusDatumGL2 W D).Hhat ⋊[(torusDatumGL2 W D).φ] W) = 1 := by
  ext x
  · change (h * x.left * h⁻¹ : torusHat) = x.left
    rw [show h * x.left = x.left * h from torusHat_mul_comm h x.left, mul_inv_cancel_right]
  · simp

/-- The Weyl element `w = [[0, 1], [1, 0]] ∈ GL₂(ℂ)` (an involution). -/
def weylElt : GL2hat :=
  ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩, Subgroup.mem_top _⟩

theorem weylElt_inv : weylElt⁻¹ = weylElt := rfl

theorem weylElt_mul_self : weylElt * weylElt = 1 := by
  nth_rewrite 1 [← weylElt_inv]; exact inv_mul_cancel _

theorem weylElt_mul_self_mul (x : GL2hat) : weylElt * (weylElt * x) = x := by
  rw [← mul_assoc, weylElt_mul_self, one_mul]

/-- `w diag(a, b) w = diag(b, a)`. -/
theorem weylElt_mul_diagUnit (p : ℂˣ × ℂˣ) : weylElt * diagUnit p * weylElt = diagUnit p.swap := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylElt, diagUnit, Matrix.mul_apply, Fin.sum_univ_two]

theorem weylElt_conj_mem (t : torusHat) : weylElt * t * weylElt ∈ torusHat := by
  obtain ⟨p, hp⟩ : (t : GL2hat) ∈ Set.range diagUnit := by rw [← torusHat_eq_range]; exact t.2
  rw [← SetLike.mem_coe, torusHat_eq_range, ← hp, weylElt_mul_diagUnit]; exact ⟨_, rfl⟩

/-- The Weyl swap `diag(a, b) ↦ diag(b, a)` of the diagonal torus, conjugation by `w`. -/
def weylT : MulAut torusHat where
  toFun t := ⟨weylElt * t * weylElt, weylElt_conj_mem t⟩
  invFun t := ⟨weylElt * t * weylElt, weylElt_conj_mem t⟩
  left_inv t := Subtype.ext (by simp [mul_assoc, weylElt_mul_self, weylElt_mul_self_mul])
  right_inv t := Subtype.ext (by simp [mul_assoc, weylElt_mul_self, weylElt_mul_self_mul])
  map_mul' a b := Subtype.ext (by simp [mul_assoc, weylElt_mul_self_mul])

/-- The Weyl swap on `ᴸT = T̂ × W`, `(t, w) ↦ (w t w, w)`. -/
def weylSwap : MulAut ((torusDatumGL2 W D).Hhat ⋊[(torusDatumGL2 W D).φ] W) where
  toFun x := ⟨weylT x.left, x.right⟩
  invFun x := ⟨weylT.symm x.left, x.right⟩
  left_inv x := SemidirectProduct.ext (weylT.symm_apply_apply x.left) rfl
  right_inv x := SemidirectProduct.ext (weylT.apply_symm_apply x.left) rfl
  map_mul' x y := SemidirectProduct.ext (map_mul weylT x.left y.left) rfl

/-- `-1 ∈ GL₂(ℂ)`, central. -/
def negOne : GL2hat := ⟨-1, Subgroup.mem_top _⟩

theorem negOne_mem_center : negOne ∈ Subgroup.center GL2hat :=
  Subgroup.mem_center_iff.mpr fun g => Subtype.ext (Units.ext (by simp [negOne]))

/-- `w⁻¹ (diag(1, -1) · (-1)) w = diag(1, -1)`. -/
theorem sDiag_eq_weylElt_conj : sDiag = weylElt⁻¹ * (sDiag * (negOne * 1)) * weylElt := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylElt, sDiag, negOne]

/-- `(β, g) = (Weyl swap, w)`, `z₁ = -1`, `z₂ = 1` is a self-isomorphism of the torus datum. -/
theorem weylSwap_mem_autSet : weylSwap W D ∈ (torusDatumGL2 W D).autSet :=
  ⟨weylElt, fun _ => rfl, fun x => SemidirectProduct.ext rfl
    (by change x.right = 1 * x.right * 1; rw [one_mul, mul_one]), negOne, negOne_mem_center,
    1, mem_connectedComponentIn (Subgroup.one_mem _), sDiag_eq_weylElt_conj⟩

/-- `Out_G(T)` for the split torus of `GL₂` is neither everything nor `{[id]}`: the class
of inversion is not in it (inversion is not in `Aut_G(T)`, and `Int(T̂)` is trivial), while the
Weyl swap gives a class in it other than `[id]` (`diag(2, 1) ↦ diag(1, 2)`). -/
theorem outSet_torusDatumGL2 :
    QuotientGroup.mk (torusInv W D) ∉ (torusDatumGL2 W D).outSet ∧
      QuotientGroup.mk (weylSwap W D) ∈ (torusDatumGL2 W D).outSet ∧
      (QuotientGroup.mk (weylSwap W D) :
        MulAut _ ⧸ (MulAut.conj.comp SemidirectProduct.inl).range) ≠
        QuotientGroup.mk (MulEquiv.refl _) := by
  refine ⟨?_, ⟨_, weylSwap_mem_autSet W D, rfl⟩, fun hw => ?_⟩
  · rintro ⟨β, hβ, he⟩
    obtain ⟨h, hh⟩ := QuotientGroup.eq.mp he
    rw [MonoidHom.comp_apply, conj_inl_torusDatumGL2, eq_comm, inv_mul_eq_one] at hh
    exact torusInv_not_mem_autSet W D (hh ▸ hβ)
  · obtain ⟨h, hh⟩ := QuotientGroup.eq.mp hw
    rw [MonoidHom.comp_apply, conj_inl_torusDatumGL2, eq_comm, inv_mul_eq_one] at hh
    have h2 := congrArg (fun x => ((x.left : torusHat) : GL2hat))
      (DFunLike.congr_fun hh (SemidirectProduct.inl diagTwo))
    change weylElt * diagUnit _ * weylElt = diagUnit _ at h2
    rw [weylElt_mul_diagUnit] at h2
    have h3 := congrArg (fun x : GL2hat => ((x : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0) h2
    simp [diagUnit] at h3

end TorusDatum

/-- `Γ = Aut(μ₄)` acting tautologically. -/
abbrev ρ4 : MulAut T4 →* MulAut T4 := MonoidHom.id _

/-- The generator `ζ₄` of `μ₄` lies in the preimage of `(T̂/μ₂)^Γ`. -/
theorem ofAdd_one_mem_invariantsModCenter :
    Multiplicative.ofAdd (1 : ZMod 4) ∈ invariantsModCenter ρ4 Z4 := by
  refine Subgroup.mem_iInf.mpr fun σ => ?_
  rw [Subgroup.mem_comap, MonoidHom.div_apply, mem_Z4, div_pow]
  simp only [MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
  rw [← map_pow σ, show Multiplicative.ofAdd (1 : ZMod 4) ^ 2 = .ofAdd 2 by decide, aut_two,
    div_self']

/-- Non-instance: the class of `ζ₄` in `π_0((T̂/μ₂)^Γ) = μ₄/μ₂` is not locally trivial at the one
place `Γ`, since `ζ₄ ∉ μ₂ · T̂^Γ = μ₂`. -/
theorem classOne_not_mem_torusKernelGroup :
    (QuotientGroup.mk (QuotientGroup.mk ⟨_, ofAdd_one_mem_invariantsModCenter⟩) :
      ComponentsModCenter ρ4 Z4) ∉ torusKernelGroup ρ4 Z4 fun _ : Unit => ⊤ := by
  have : DiscreteTopology (invariantsModCenter ρ4 Z4 ⧸
      Z4.subgroupOf (invariantsModCenter ρ4 Z4)) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  rintro ⟨t, ht, hx⟩
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hx
  rw [QuotientGroup.eq] at hx
  have h1 := (isClopen_discrete {(1 : invariantsModCenter ρ4 Z4 ⧸
    Z4.subgroupOf (invariantsModCenter ρ4 Z4))}).connectedComponent_subset (Set.mem_singleton 1) hx
  rw [Set.mem_singleton_iff, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv,
    mem_Z4] at h1
  change ((t : T4)⁻¹ * Multiplicative.ofAdd 1) ^ 2 = 1 at h1
  have hle : (Z4 ⊔ ⨅ σ ∈ (⊤ : Subgroup (MulAut T4)),
      ((ρ4 σ).toMonoidHom / MonoidHom.id T4).ker) ≤ Z4 := by
    refine sup_le le_rfl (le_trans (iInf₂_le (MulEquiv.inv T4) (Subgroup.mem_top _)) ?_)
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.div_apply] at hx
    change x⁻¹ / x = 1 at hx
    rw [mem_Z4, pow_two]
    nth_rewrite 1 [← div_eq_one.mp hx]
    exact inv_mul_cancel x
  have h2 := (mem_Z4 _).mp (hle (Subgroup.mem_iInf.mp (Subgroup.mem_subgroupOf.mp ht) ()))
  have h3 : Multiplicative.ofAdd (1 : ZMod 4) ^ 2 = 1 := by
    rw [← mul_inv_cancel_left (t : T4) (Multiplicative.ofAdd 1), mul_pow, h2, h1, one_mul]
  exact absurd h3 (by decide)

/-- The class of `ζ₄` is a nontrivial element of `π_0((T̂/μ₂)^Γ)`. -/
theorem classOne_ne_one :
    (QuotientGroup.mk (QuotientGroup.mk ⟨_, ofAdd_one_mem_invariantsModCenter⟩) :
      ComponentsModCenter ρ4 Z4) ≠ 1 :=
  fun h => classOne_not_mem_torusKernelGroup (by rw [h]; exact Subgroup.one_mem _)

/-- Degenerate (`G = G_sc`, `Z(Ĝ) = 1`, local): `K(T/F_v) = π_0(T̂^{Γ_v})`. -/
theorem torusKernelGroup_sc_eq_top {Γ Th : Type*} [Group Γ] [CommGroup Th] [TopologicalSpace Th]
    [IsTopologicalGroup Th] (ρT : Γ →* MulAut Th) :
    torusKernelGroup ρT ⊥ (fun _ : Unit => ⊤) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨t, Subgroup.mem_subgroupOf.mpr (Subgroup.mem_iInf.mpr fun _ => Subgroup.mem_sup_right
    (Subgroup.mem_iInf.mpr fun σ => Subgroup.mem_iInf.mpr fun _ => ?_)), rfl⟩
  exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp (Subgroup.mem_comap.mp
    (Subgroup.mem_iInf.mp t.2 σ)))

/-- One class `δ'`, image of `(δ, κ)`, two adelic classes with `f_G = (1, 2)`,
`κ = (1, -1)`: `f'(δ') = 1 - 2 = -1` (the stable integral would give `3`). -/
theorem kappaTransform_example :
    kappaTransform (Δ' := Unit) (Δ := Unit) (K := fun _ => Unit) (C := fun _ => Fin 2)
      (fun _ => some ⟨(), ()⟩) (fun _ _ => ![1, -1]) (fun _ => ![1, 2]) () = -1 := by
  norm_num [kappaTransform, tsum_fintype, Fin.sum_univ_two]

/-- Degenerate: `f'(δ') = 0` when `δ'` is not an image from `G`. -/
theorem kappaTransform_none {Δ' Δ : Type*} {K C : Δ → Type*} (pair : ∀ δ, K δ → C δ → ℂ)
    (fG : ∀ δ, C δ → ℂ) (δ' : Δ') :
    kappaTransform (fun _ => (none : Option (Σ δ, K δ))) pair fG δ' = 0 := rfl

/-- One place, all spaces `ℂ`, local transfer the identity: the global transfer is the identity. -/
def identityTransfer : GlobalTransfer (V := Unit) (Hv := fun _ => ℂ) (Sv := fun _ => ℂ)
    (fun _ => LinearMap.id) (fun _ => 1) (fun _ => 1) (fun f => f ()) (fun g => g ()) where
  toLinearMap := LinearMap.id
  eventually_map_unit := Filter.Eventually.of_forall fun _ => rfl
  map_pure _ _ := rfl

/-- Characterisation: the global transfer is determined by the local ones on pure tensors. -/
theorem globalTransfer_unique (T : GlobalTransfer (V := Unit) (Hv := fun _ => ℂ)
    (Sv := fun _ => ℂ) (fun _ => LinearMap.id) (fun _ => 1) (fun _ => 1) (fun f => f ())
    (fun g => g ())) : T.toLinearMap = LinearMap.id :=
  LinearMap.ext fun x => by
    simpa using T.map_pure (fun _ => x)
      (by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot)

/-- Non-instance: the zero map is not a global transfer of the identity. -/
theorem not_zero_globalTransfer : ¬ ∃ T : GlobalTransfer (V := Unit) (Hv := fun _ => ℂ)
    (Sv := fun _ => ℂ) (fun _ => LinearMap.id) (fun _ => 1) (fun _ => 1) (fun f => f ())
    (fun g => g ()), T.toLinearMap = 0 := by
  rintro ⟨T, hT⟩
  have := globalTransfer_unique T
  rw [hT] at this
  simpa using LinearMap.congr_fun this 1

/-- The standard finite model: two places, `H_v = ℂ²` with unit `1_{K_v} = (1, 0)`, `S_v = ℂ` with
unit `1`, the local transfer the (non-injective, non-scalar) first projection, `H = ⨂_v H_v`,
`S = ⨂_v S_v`, pure tensors `PiTensorProduct.tprod`, the global transfer `PiTensorProduct.map`. -/
def piTensorTransfer : GlobalTransfer (V := Fin 2) (Hv := fun _ => ℂ × ℂ) (Sv := fun _ => ℂ)
    (fun _ => LinearMap.fst ℂ ℂ ℂ) (fun _ => (1, 0)) (fun _ => 1)
    (PiTensorProduct.tprod ℂ) (PiTensorProduct.tprod ℂ) where
  toLinearMap := PiTensorProduct.map fun _ => LinearMap.fst ℂ ℂ ℂ
  eventually_map_unit := Filter.Eventually.of_forall fun _ => rfl
  map_pure f _ := PiTensorProduct.map_tprod _ f

section FundamentalLemma

variable (O : Type*) [CommRing O] (H H' : Type*) [CommRing H] [HopfAlgebra O H] [CommRing H']
  [HopfAlgebra O H'] (F : Type*) [CommRing F] [Algebra O F]

/-- Both test functions are `1` at the identity (`1_{K_v}`, `1_{K'_v}`, not `0`). -/
theorem fundamentalLemma_unit : FundamentalLemma O H H' F fun f h => f 1 = 1 ∧ h 1 = 1 :=
  ⟨indicator_one_one _, indicator_one_one _⟩

/-- For `G' = G` (the trivial datum) and transfer the identity, the fundamental lemma holds. -/
theorem fundamentalLemma_eq_of_same : FundamentalLemma O H H F Eq := rfl

/-- Non-instance: the unit of the spherical algebra of `G'` is not transferred to `0`. -/
theorem not_fundamentalLemma_zero : ¬ FundamentalLemma O H H' F fun _ h => h = 0 := fun h => by
  have := (indicator_one_one _).symm.trans (congrFun h 1)
  simp at this

end FundamentalLemma

/-- For `G = G' = 𝔾_m` over `ℤ`, `F = ℚ`, `K_v = G(ℤ)` is proper in `G(ℚ)`:
`1_{K_v}(2) = 0` (the indicator of all of `G(ℚ)` would give `1`). -/
theorem fundamentalLemma_Gm_two :
    FundamentalLemma ℤ ParahoricSanity.Gm ParahoricSanity.Gm ℚ
      fun f _ => f (ParahoricSanity.pt (Units.mk0 (2 : ℚ) two_ne_zero)) = 0 :=
  Set.indicator_of_notMem ParahoricSanity.pt_two_not_mem_hyperspecial _

/-- `a^G = 2`, `ι = 3`, `f' = 5` on one image class gives `30`. -/
theorem stableRegEllForm_example :
    stableRegEllForm (Δ' := Unit) (Δ := Unit) (K := fun _ => Unit) (fun _ => some ⟨(), ()⟩)
      (fun _ => 2) (fun _ => 3) (fun _ => 5) = 30 := by
  norm_num [stableRegEllForm, tsum_fintype]

/-- Degenerate: `S^{G'}_{G-reg,ell}(0) = 0`. -/
theorem stableRegEllForm_zero {Δ' Δ : Type*} {K : Δ → Type*} (img : Δ' → Option (Σ δ, K δ))
    (aG ιG : Δ → ℂ) : stableRegEllForm img aG ιG 0 = 0 := by
  simp [stableRegEllForm]

/-- `ᴸG' = ℂˣ × ℂˣ` over `W = ℂˣ` (`π = snd`, section `s = inr`), `ξ'_+ = id`,
`p = (·)² ∘ snd` (killing `ker π = ℂˣ × 1`) and `LL` the identity: `p ∘ ξ'_+ ∘ s` is squaring,
not the identity, so `η_+(2) = 4` (the trivial parameter would give `1`). -/
theorem etaPlus_example :
    ((etaPlus (W := ℂˣ) (A := ℂˣ) (MonoidHom.snd ℂˣ ℂˣ) (MonoidHom.inr ℂˣ ℂˣ) (by ext; rfl)
      (MonoidHom.id _) ((powMonoidHom 2).comp (MonoidHom.snd ℂˣ ℂˣ))
      (fun x hx => by rw [MonoidHom.mem_ker] at hx ⊢; simp_all) fun φ => φ)
      (Units.mk0 2 two_ne_zero) : ℂ) = 4 := by
  norm_num [etaPlus]

/-- Degenerate: a trivial `ᴸĈ'_+` gives `η_+ = LL(1)`. -/
theorem etaPlus_one {W L Lp Lc A : Type*} [Group W] [Group L] [Group Lp] [Group Lc] [Group A]
    (π : L →* W) (s : W →* L) (hs : π.comp s = MonoidHom.id W) (ξ : L →* Lp)
    (LL : (W →* Lc) → A →* ℂˣ) :
    etaPlus π s hs ξ (1 : Lp →* Lc) (fun _ _ => MonoidHom.mem_ker.mpr rfl) LL = LL 1 := by
  simp [etaPlus]

/-- Characterisation: `η_+` does not depend on the section `s` of `π : ᴸG' → W` (`p ∘ ξ'_+`
kills `ker π = Ĝ'` by the definition's hypothesis, the dual exact sequence `Ĝ' → Ĝ'_+ → Ĉ'_+`):
two sections differ by `ker π`. -/
theorem etaPlus_indep {W L Lp Lc A : Type*} [Group W] [Group L] [Group Lp] [Group Lc] [Group A]
    (π : L →* W) (s₁ s₂ : W →* L) (h₁ : π.comp s₁ = MonoidHom.id W)
    (h₂ : π.comp s₂ = MonoidHom.id W) (ξ : L →* Lp) (p : Lp →* Lc) (hp : π.ker ≤ (p.comp ξ).ker)
    (LL : (W →* Lc) → A →* ℂˣ) : etaPlus π s₁ h₁ ξ p hp LL = etaPlus π s₂ h₂ ξ p hp LL := by
  simp only [etaPlus]
  congr 1
  ext w
  have hw : (s₁ w)⁻¹ * s₂ w ∈ π.ker := by
    have e₁ := DFunLike.congr_fun h₁ w
    have e₂ := DFunLike.congr_fun h₂ w
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at e₁ e₂
    rw [MonoidHom.mem_ker, map_mul, map_inv, e₁, e₂, inv_mul_cancel]
  have h := hp hw
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  simpa using h

/-- Two classes with representatives `1`, `2` in `T = ℂ`, one root `id`: only the class of
`2` is `H`-regular, so the `H`-regular part of `Σ 1` is `1`, not `2`. -/
theorem hRegularPart_example :
    hRegularPart (fun b : Bool => if b then (1 : ℂ) else 2) {MonoidHom.id ℂ} (fun _ => 1) = 1 := by
  norm_num [hRegularPart, tsum_fintype, Fintype.sum_bool, Set.indicator_apply]

/-- Degenerate: with no roots (`H` a torus) every class is `H`-regular. -/
theorem hRegularPart_empty {Γc T M : Type*} [Monoid T] [Monoid M] (rep : Γc → T) (c : Γc → ℂ) :
    hRegularPart rep (∅ : Set (T →* M)) c = ∑' γ, c γ := by
  simp [hRegularPart]

end Endoscopy.TransferSanity

namespace RefinedNotions.LanglandsShelstadDatum

open Endoscopy Endoscopy.TransferSanity Matrix Topology

section Stabiliser

/-- Every point of `Ĝ'` is fixed by an open subgroup of `W`. -/
theorem isOpen_setOf_apply_eq {W : Type*} [Group W] [TopologicalSpace W] [ContinuousMul W] {n : ℕ}
    {Ghat : Subgroup (GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat} {ι : Type*}
    {D : ι → Subgroup W} (E : LanglandsShelstadDatum ρG D) (t : E.Hhat) :
    IsOpen {w | E.ρH w t = t} :=
  Subgroup.isOpen_mono (H₁ := E.ρH.ker) (H₂ := (MulAction.stabilizer (MulAut E.Hhat) t).comap E.ρH)
    (fun w hw => by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hw]
      exact one_mem _) E.isOpen_ker

/-- An indiscrete group acts trivially on `Ĝ'`: a nontrivial action would be discontinuous. -/
theorem ρH_eq_one_of_indiscrete {W : Type} [Group W] [TopologicalSpace W] [IndiscreteTopology W]
    (E : LanglandsShelstadDatum (1 : W →* MulAut GL2hat) fun _ : Unit => ⊤) : E.ρH = 1 := by
  refine MonoidHom.ext fun w => ?_
  rcases (IndiscreteTopology.isOpen_iff _).1 E.isOpen_ker with h | h
  · exact absurd (h ▸ one_mem E.ρH.ker : (1 : W) ∈ (∅ : Set W)) (Set.notMem_empty _)
  · exact MonoidHom.mem_ker.1 (h ▸ Set.mem_univ w : w ∈ (E.ρH.ker : Set W))

/-- For `W = ℤ`, a power of the generator acts trivially on `Ĝ'`. -/
theorem exists_ρH_pow_eq_one (E : LanglandsShelstadDatum
    (1 : Multiplicative ℤ →* MulAut GL2hat) fun _ : Unit => ⊤) :
    ∃ k ≠ 0, E.ρH (.ofAdd 1) ^ k = 1 := by
  have := E.finiteIndex_ker
  obtain ⟨k, hk, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := E.ρH.ker)) (.ofAdd 1)
  exact ⟨k, hk.ne', by rw [← map_pow]; exact h⟩

end Stabiliser

/-! ### Quadratic characters and `SL₂` -/

section Quadratic

/-- The symmetric form `x₀ y₂ + x₁ y₁ + x₂ y₀` on `ℂ³`. -/
abbrev form : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- `SO₃(ℂ)`, the dual group of `SL₂`. -/
def SO3 : Subgroup (GeneralLinearGroup (Fin 3) ℂ) where
  carrier := {g | g.1ᵀ * form * g.1 = form ∧ g.1.det = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, by simp [ha', hb']⟩
    calc _ = b.1ᵀ * (a.1ᵀ * form * a.1) * b.1 := by simp [transpose_mul, Matrix.mul_assoc]
      _ = form := by rw [ha, hb]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    have h1 : a.1 * a⁻¹.1 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    have h2 : a⁻¹.1ᵀ * a.1ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    refine ⟨?_, by simp [ha']⟩
    calc _ = a⁻¹.1ᵀ * (a.1ᵀ * form * a.1) * a⁻¹.1 := by rw [ha]
      _ = (a⁻¹.1ᵀ * a.1ᵀ) * form * (a.1 * a⁻¹.1) := by simp only [Matrix.mul_assoc]
      _ = form := by rw [h1, h2]; simp

/-- The matrix `diag(a, 1, b)`. -/
def diagMat (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![a, 0, 0; 0, 1, 0; 0, 0, b]

/-- The matrix that exchanges the outer coordinates and changes the sign of the middle one. -/
def swapMat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem diagMat_mul (a b c d : ℂ) : diagMat a b * diagMat c d = diagMat (a * c) (b * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat, Matrix.mul_apply, Fin.sum_univ_three]

theorem diagMat_one : diagMat 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat]

theorem swapMat_mul_self : swapMat * swapMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_three]

/-- `ℂˣ → SO₃(ℂ)`, `t ↦ diag(t, 1, t⁻¹)`. -/
def torusHom : ℂˣ →* SO3 where
  toFun t := ⟨⟨diagMat t (t⁻¹ : ℂˣ), diagMat (t⁻¹ : ℂˣ) t,
      by rw [diagMat_mul, Units.mul_inv, Units.inv_mul, diagMat_one],
      by rw [diagMat_mul, Units.mul_inv, Units.inv_mul, diagMat_one]⟩, by
    refine ⟨?_, by simp [diagMat, det_fin_three]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMat, Matrix.mul_apply, Fin.sum_univ_three]⟩
  map_one' := Subtype.ext (Units.ext (by
    change diagMat _ _ = 1
    rw [inv_one]
    exact diagMat_one))
  map_mul' a b := Subtype.ext (Units.ext (by
    change diagMat _ _ = diagMat _ _ * diagMat _ _
    rw [diagMat_mul, mul_inv, Units.val_mul, Units.val_mul]))

/-- The Weyl element of `SO₃(ℂ)`. -/
def weyl : SO3 := ⟨⟨swapMat, swapMat, swapMat_mul_self, swapMat_mul_self⟩, by
  refine ⟨?_, by simp [swapMat, det_fin_three]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_three]⟩

theorem weyl_mul_self : weyl * weyl = 1 := Subtype.ext (Units.ext weyl.1.mul_inv)

theorem weyl_mul_torusHom (t : ℂˣ) : weyl * torusHom t = torusHom t⁻¹ * weyl := by
  refine Subtype.ext (Units.ext ?_)
  change swapMat * diagMat _ _ = diagMat _ _ * swapMat
  rw [inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapMat, diagMat, Matrix.mul_apply, Fin.sum_univ_three]

theorem continuous_entry (i j : Fin 3) : Continuous fun g : SO3 => g.1.1 i j :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j

theorem continuous_torusHom : Continuous torusHom := by
  have key (f g : ℂˣ → ℂ) (hf : Continuous f) (hg : Continuous g) :
      Continuous fun t => diagMat (f t) (g t) := continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp [diagMat] <;> first | assumption | exact continuous_const
  have h := Units.continuous_val.comp (continuous_inv (G := ℂˣ))
  exact Continuous.subtype_mk (Units.continuous_iff.2
    ⟨key _ _ Units.continuous_val h, key _ _ h Units.continuous_val⟩) _

theorem isEmbedding_torusHom : IsEmbedding torusHom := by
  refine IsEmbedding.of_comp continuous_torusHom
    (g := fun x : SO3 => (x.1.1 0 0, MulOpposite.op (x.1.1 2 2)))
    ((continuous_entry 0 0).prodMk (MulOpposite.continuous_op.comp (continuous_entry 2 2))) ?_
  exact Units.isEmbedding_embedProduct

/-- An element of `SO₃(ℂ)` that commutes with `diag(-1, 1, -1)` has `±1` in the middle. If it is
`1`, the element lies in the torus. -/
theorem mem_range_torusHom {g : SO3} (hg : g ∈ Subgroup.centralizer {torusHom (-1)}) :
    (g.1.1 1 1 = 1 ∨ g.1.1 1 1 = -1) ∧ (g.1.1 1 1 = 1 → g ∈ torusHom.range) := by
  have hc := congrArg (fun x : SO3 => x.1.1) (Subgroup.mem_centralizer_singleton_iff.1 hg)
  change g.1.1 * diagMat _ _ = diagMat _ _ * g.1.1 at hc
  have e (i j) := congrFun (congrFun hc i) j
  have e01 := e 0 1; have e10 := e 1 0; have e12 := e 1 2; have e21 := e 2 1
  simp [diagMat, Matrix.mul_apply, Fin.sum_univ_three] at e01 e10 e12 e21
  have h01 : g.1.1 0 1 = 0 := by linear_combination (1 / 2) * e01
  have h10 : g.1.1 1 0 = 0 := by linear_combination (-1 / 2) * e10
  have h12 : g.1.1 1 2 = 0 := by linear_combination (-1 / 2) * e12
  have h21 : g.1.1 2 1 = 0 := by linear_combination (1 / 2) * e21
  obtain ⟨hJ, hd⟩ := g.2
  have f (i j) := congrFun (congrFun hJ i) j
  have f00 := f 0 0; have f02 := f 0 2; have f22 := f 2 2; have f11 := f 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, h01, h10, h12, h21] at f00 f02 f22 f11
  rw [det_fin_three] at hd
  simp [h01, h10, h12, h21] at hd
  refine ⟨mul_self_eq_one_iff.1 f11, fun h => ?_⟩
  have had : g.1.1 0 0 * g.1.1 2 2 = 1 := by
    rw [h] at hd; linear_combination (1 / 2) * (hd + f02)
  have h20 : g.1.1 2 0 = 0 := (mul_eq_zero.1 (by linear_combination (1 / 2) * f00 :
    g.1.1 0 0 * g.1.1 2 0 = 0)).resolve_left (left_ne_zero_of_mul_eq_one had)
  have h02 : g.1.1 0 2 = 0 := (mul_eq_zero.1 (by linear_combination (1 / 2) * f22 :
    g.1.1 0 2 * g.1.1 2 2 = 0)).resolve_right (right_ne_zero_of_mul_eq_one had)
  refine ⟨⟨g.1.1 0 0, g.1.1 2 2, had, by rw [mul_comm]; exact had⟩, Subtype.ext (Units.ext ?_)⟩
  change diagMat (g.1.1 0 0) (g.1.1 2 2) = g.1.1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagMat, h01, h10, h12, h21, h20, h02, h]

theorem isPreconnected_range_torusHom : IsPreconnected (torusHom.range : Set SO3) := by
  have h : (torusHom.range : Set SO3) =
      Set.range fun z : ℂ => torusHom (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)) := by
    ext g
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Complex.log t, congrArg torusHom (Units.ext (Complex.exp_log t.ne_zero))⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl⟩
  rw [h]
  refine isPreconnected_range (continuous_torusHom.comp
    (Units.continuous_iff.2 ⟨Complex.continuous_exp, ?_⟩))
  change Continuous fun z : ℂ => (Complex.exp z)⁻¹
  simp_rw [← Complex.exp_neg]
  exact Complex.continuous_exp.comp continuous_neg

/-- On a connected subset of the centraliser of `diag(-1, 1, -1)` that contains `1`, the entry in
the middle is `1`. -/
theorem middle_eq_one {A : Set SO3} (hA : A ⊆ Subgroup.centralizer {torusHom (-1)})
    (h1 : (1 : SO3) ∈ A) {g : SO3} (hg : g ∈ connectedComponentIn A 1) : g.1.1 1 1 = 1 := by
  have hfin : ({1, -1} : Set ℂ).Countable := (Set.toFinite _).countable
  have hs := hfin.isTotallyDisconnected _
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (mem_range_torusHom (hA (connectedComponentIn_subset _ _ hx))).1)
    ((isPreconnected_connectedComponentIn (F := A) (x := 1)).image _
      (continuous_entry 1 1).continuousOn)
  simpa using hs ⟨g, hg, rfl⟩ ⟨1, mem_connectedComponentIn h1, rfl⟩

theorem range_torusHom : (torusHom.range : Set SO3) =
    connectedComponentIn (Subgroup.centralizer {torusHom (-1)} : Set SO3) 1 := by
  refine Set.Subset.antisymm (isPreconnected_range_torusHom.subset_connectedComponentIn
    torusHom.range.one_mem ?_) fun g hg => (mem_range_torusHom
      (connectedComponentIn_subset _ _ hg)).2 (middle_eq_one subset_rfl (one_mem _) hg)
  rintro _ ⟨t, rfl⟩
  exact Subgroup.mem_centralizer_singleton_iff.2 (by rw [← map_mul, ← map_mul, mul_comm])

/-- `±1` acts on `ℂˣ` by `t ↦ t^{±1}`. -/
def signAction : ℤˣ →* MulAut ℂˣ where
  toFun u :=
    { toFun := fun t => t ^ (u : ℤ)
      invFun := fun t => t ^ (u : ℤ)
      left_inv := fun t => by
        change (t ^ (u : ℤ)) ^ (u : ℤ) = t
        rw [← _root_.zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      right_inv := fun t => by
        change (t ^ (u : ℤ)) ^ (u : ℤ) = t
        rw [← _root_.zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      map_mul' := fun a b => mul_zpow a b _ }
  map_one' := by ext t; simp
  map_mul' u v := by
    refine MulEquiv.ext fun t => ?_
    change t ^ ((u * v : ℤˣ) : ℤ) = (t ^ (v : ℤ)) ^ (u : ℤ)
    rw [← _root_.zpow_mul, mul_comm, Units.val_mul]

theorem signAction_apply (u : ℤˣ) (t : ℂˣ) : signAction u t = t ^ (u : ℤ) := rfl

/-- `-1` goes to the Weyl element. -/
def weylHom : ℤˣ →* SO3 where
  toFun u := if u = 1 then 1 else weyl
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [h, weyl_mul_self]

theorem weylHom_mul_torusHom (u : ℤˣ) (t : ℂˣ) :
    weylHom u * torusHom t = torusHom (signAction u t) * weylHom u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [signAction_apply]
    simpa [weylHom, show (-1 : ℤˣ) ≠ 1 by decide] using weyl_mul_torusHom t

theorem isSemisimple_torusHom_neg_one :
    Module.End.IsSemisimple (Matrix.toLin' (torusHom (-1)).1.1) := by
  have h : Matrix.toLin' (torusHom (-1)).1.1 ^ 2 = 1 := by
    have h2 : torusHom (-1) * torusHom (-1) = 1 := by rw [← map_mul]; simp
    rw [← Matrix.toLin'_pow, pow_two,
      show (torusHom (-1)).1.1 * (torusHom (-1)).1.1 = 1 from congrArg (fun x : SO3 => x.1.1) h2,
      Matrix.toLin'_one]
    rfl
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ 2 - Polynomial.C 1) ?_ ?_
  · exact (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  · simp [h]

variable {W : Type} [Group W] [TopologicalSpace W] {ι : Type*} (D : ι → Subgroup W) {χ : W →* ℤˣ}

/-- The endoscopic datum of `SL₂` attached to a quadratic character `χ` of `W`. The endoscopic group
is the torus of norm one elements of the quadratic extension, with the dual group `ℂˣ`. -/
def quadraticDatum [IsTopologicalGroup W] (hχ : Continuous χ) :
    LanglandsShelstadDatum (1 : W →* MulAut SO3) D where
  Hhat := ℂˣ
  ρH := signAction.comp χ
  isOpen_ker := Subgroup.isOpen_mono (H₁ := χ.ker)
    (fun w hw => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hw, map_one])
    ((isOpen_discrete {(1 : ℤˣ)}).preimage hχ)
  finiteIndex_ker := Subgroup.finiteIndex_of_le (H := χ.ker) fun w hw => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hw, map_one]
  φ := signAction.comp χ
  outer_eq w := ⟨1, fun x => by simp⟩
  s := torusHom (-1)
  isSemisimple_s := isSemisimple_torusHom_neg_one
  η := torusHom
  isEmbedding_η := isEmbedding_torusHom
  ξ :=
    { toHom :=
        { toFun := fun x => ⟨torusHom x.left * weylHom (χ x.right), x.right⟩
          map_one' := SemidirectProduct.ext (by
            change torusHom 1 * weylHom (χ 1) = 1
            simp) rfl
          map_mul' := fun x y => by
            refine SemidirectProduct.ext ?_ rfl
            change torusHom (x.left * signAction (χ x.right) y.left) *
              weylHom (χ (x.right * y.right)) =
                torusHom x.left * weylHom (χ x.right) * (torusHom y.left * weylHom (χ y.right))
            rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc,
              ← mul_assoc (weylHom _) (torusHom _), weylHom_mul_torusHom, mul_assoc] }
      right_toHom := fun _ => rfl
      toHom_inl := fun h => SemidirectProduct.ext (by
        change torusHom h * weylHom (χ 1) = torusHom h
        simp) rfl
      continuous_toHom := ((continuous_torusHom.comp continuous_fst).mul
        (continuous_of_discreteTopology.comp (hχ.comp continuous_snd))).prodMk continuous_snd }
  range_eq := range_torusHom
  exists_cocycle := ⟨fun _ => 1, fun _ => one_mem _, fun x => by
    refine SemidirectProduct.ext ?_ (by simp)
    change (torusHom x.left * weylHom (χ x.right)) * torusHom (-1) =
      torusHom (-1) * (torusHom x.left * weylHom (χ x.right)) * 1
    have h : signAction (χ x.right) (-1) = -1 := by
      rw [signAction_apply]
      rcases Int.units_eq_one_or (χ x.right) with h | h <;> rw [h] <;> simp
    rw [mul_assoc, weylHom_mul_torusHom, h, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      mul_comm], fun i => ⟨1, one_mem _, fun w _ => by simp⟩⟩

theorem isElliptic_quadraticDatum [IsTopologicalGroup W] (hχ : Continuous χ) (h1 : χ ≠ 1) :
    (quadraticDatum D hχ).IsElliptic := by
  obtain ⟨σ, hσ⟩ : ∃ σ, χ σ ≠ 1 := by
    by_contra! h
    exact h1 (MonoidHom.ext h)
  have hσ' := (Int.units_eq_one_or (χ σ)).resolve_left hσ
  set A : Set SO3 := ((quadraticDatum D hχ).centralizerξ : Set SO3)
  have key : ∀ g ∈ A, g ∈ Subgroup.centralizer {torusHom (-1)} ∧ weyl * g = g * weyl := by
    intro g hg
    have h (x) : (quadraticDatum D hχ).ξ.toHom x * .inl g =
        .inl g * (quadraticDatum D hχ).ξ.toHom x := Subgroup.mem_centralizer_iff.1 hg _ ⟨x, rfl⟩
    constructor
    · have := congrArg SemidirectProduct.left (h (.inl (-1 : ℂˣ)))
      change torusHom (-1) * weylHom (χ 1) * g = g * (torusHom (-1) * weylHom (χ 1)) at this
      rw [map_one, map_one, mul_one] at this
      exact Subgroup.mem_centralizer_singleton_iff.2 this.symm
    · have := congrArg SemidirectProduct.left (h (SemidirectProduct.inr σ))
      change torusHom 1 * weylHom (χ σ) * g = g * (torusHom 1 * weylHom (χ σ)) at this
      rw [map_one, one_mul, hσ'] at this
      simpa [weylHom, show (-1 : ℤˣ) ≠ 1 by decide] using this
  have hA : A ⊆ Subgroup.centralizer {torusHom (-1)} := fun g hg => (key g hg).1
  have h1A : (1 : SO3) ∈ A := Subgroup.one_mem _
  have hform : ∀ g ∈ connectedComponentIn A 1,
      ∃ t : ℂˣ, torusHom t = g ∧ (t : ℂ) ∈ ({1, -1} : Set ℂ) := by
    intro g hg
    have hgA := connectedComponentIn_subset _ _ hg
    obtain ⟨t, rfl⟩ := (mem_range_torusHom (hA hgA)).2 (middle_eq_one hA h1A hg)
    refine ⟨t, rfl, ?_⟩
    have h2 := (key _ hgA).2
    rw [weyl_mul_torusHom] at h2
    have h3 : t⁻¹ = t := isEmbedding_torusHom.injective (mul_right_cancel h2)
    exact mul_self_eq_one_iff.1 (by nth_rewrite 1 [← h3]; exact t.inv_mul : (t : ℂ) * t = 1)
  intro g hg
  have hfin : ({1, -1} : Set ℂ).Countable := (Set.toFinite _).countable
  have hs := hfin.isTotallyDisconnected _
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, rfl, ht⟩ := hform x hx
      exact ht)
    ((isPreconnected_connectedComponentIn (F := A) (x := 1)).image _
      (continuous_entry 0 0).continuousOn)
  obtain ⟨t, rfl, -⟩ := hform g hg
  have h5 := hs ⟨_, hg, rfl⟩ ⟨1, mem_connectedComponentIn h1A, rfl⟩
  have h6 : t = 1 := Units.ext (h5.trans (Matrix.one_apply_eq _))
  rw [h6, map_one]
  exact one_mem _

/-- `SL₂` has an endoscopic datum with the dual group `ℂˣ`, on which `w` acts by `t ↦ t^{χ(w)}`, for
every continuous character `χ : W → {±1}` and for no other. It is elliptic for `χ ≠ 1`. -/
theorem exists_quadratic_iff [IsTopologicalGroup W] :
    (∃ (E : LanglandsShelstadDatum (1 : W →* MulAut SO3) D) (e : ℂˣ ≃* E.Hhat),
      (∀ w t, E.ρH w (e t) = e (t ^ (χ w : ℤ))) ∧ (χ ≠ 1 → E.IsElliptic)) ↔ Continuous χ := by
  refine ⟨fun ⟨E, e, h, _⟩ => ?_, fun hχ => ⟨quadraticDatum D hχ, MulEquiv.refl _, fun _ _ => rfl,
    isElliptic_quadraticDatum D hχ⟩⟩
  refine continuous_of_continuousAt_one _ ?_
  refine (tendsto_const_nhds (x := χ 1)).congr' ?_
  filter_upwards [(isOpen_setOf_apply_eq E (e (Units.mk0 2 two_ne_zero))).mem_nhds
    (show E.ρH 1 (e _) = e _ by rw [map_one]; rfl)] with w hw
  have hw' : E.ρH w (e (Units.mk0 2 two_ne_zero)) = e (Units.mk0 2 two_ne_zero) := hw
  rw [h, e.injective.eq_iff] at hw'
  rw [map_one]
  refine ((Int.units_eq_one_or _).resolve_right fun hm => ?_).symm
  rw [hm] at hw'
  have := congrArg Units.val hw'
  norm_num at this

end Quadratic

end RefinedNotions.LanglandsShelstadDatum
