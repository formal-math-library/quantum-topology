/-
Spin values are residues of regluings.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.GlueResidue
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinBand
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinGluing
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.Straightening
import Canon.Surface.JohnsonHomomorphism.Proofs.TauGlue

/-!
# Spin values are Birman–Craggs residues

A splitting of the sphere and an embedding of the surface give, after straightening and smoothing,
a linking form on the classes of a marking.  Up to one sign it is a Seifert form, and each of its
spin values is the residue of the mapping class with that action: the composite of the bands of a
spin word is, up to isotopy, the extension of a representative of the class.

## Main results

* `StableMappingClass.BaseBand.exists_sign_forall_spinValues`: for given smoothing data;
* `StableMappingClass.BaseBand.exists_seifertForm`: for every splitting and embedding.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace StableMappingClass

open StableMappingClass.Torelli (HandleFree)

open BirmanCraggs
open Surface (diffeoGroup Mod torelliGroup IsBirmanCraggsValue)
open Surface.Johnson (wordStabilizer)

/-- The sign of a form does not change its values. -/
theorem BirmanCraggs.qval_units_smul {g : ℕ} (τ : ℤˣ) (M : Matrix (Idx g) (Idx g) ℤ)
    (v : Idx g → ℤ) : qval ((τ : ℤ) • M) v = qval M v := by
  rcases Int.units_eq_one_or τ with rfl | rfl <;>
    simp [qval, Matrix.neg_mulVec, ZMod.neg_eq_self_mod_two]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S} {g g' : ℕ} [NeZero g]
  {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {μ : FundamentalGroup S x₀ ≃* HandleFree g}

omit [T2Space S] in
/-- The composite of a word of bands which extend diffeomorphisms of the surface extends one
acting as the word. -/
theorem exists_toDiffeomorph_eq_extendFun {i : C(S, Surface.standard g')} (hinj : Injective i)
    (band : MulAut (HandleFree g) × ℤˣ → Canon.SignedBand (Surface.standard g'))
    (w : List (MulAut (HandleFree g) × ℤˣ))
    (h : ∀ l ∈ w, ∃ f : diffeoGroup o (∅ : Set S),
      markedAction hx₀ μ (QuotientGroup.mk f) = letterAut l ∧
        ⇑(band l).twist = extendFun i (f : S ≃ₜ S)) :
    ∃ f : diffeoGroup o (∅ : Set S), markedAction hx₀ μ (QuotientGroup.mk f) = wordAut w ∧
      ⇑(Canon.TwistWord.toDiffeomorph (w.map band)) = extendFun i (f : S ≃ₜ S) := by
  induction w with
  | nil =>
    refine ⟨1, by simp [wordAut], funext fun y => ?_⟩
    by_cases hy : y ∈ range i
    · obtain ⟨s, rfl⟩ := hy
      rw [extendFun_apply hinj]
      rfl
    · rw [extendFun_of_notMem _ hy]
      rfl
  | cons l w ih =>
    obtain ⟨f, hf, hf'⟩ := h l (by simp)
    obtain ⟨k, hk, hk'⟩ := ih fun m hm => h m (by simp [hm])
    refine ⟨k * f, ?_, funext fun y => ?_⟩
    · rw [QuotientGroup.mk_mul, map_mul, hk, hf]
      simp [wordAut]
    · show Canon.TwistWord.toDiffeomorph (w.map band) ((band l).twist y) = _
      rw [congrFun hf' y, congrFun hk']
      by_cases hy : y ∈ range i
      · obtain ⟨s, rfl⟩ := hy
        rw [extendFun_apply hinj, extendFun_apply hinj, extendFun_apply hinj]
        rfl
      · rw [extendFun_of_notMem _ hy, extendFun_of_notMem _ hy, extendFun_of_notMem _ hy]

namespace BaseBand

variable (B : BaseBand o hx₀ μ) {H₁ H₂ : Set Canon.SphereThree} {e : S → Canon.SphereThree}

include B in
/-- **Spin values are residues**: for a straightening of the splitting and a smoothing of the
embedding there is a sign which makes the linking form a Seifert form whose spin values are the
residues. -/
theorem exists_sign_forall_spinValues (hS : Surface.IsOfType S g 1 0)
    (htr : Torelli.IsPairTransitive g) (hz : ∀ φ : Mod o (∅ : Set S),
      markedAction hx₀ μ φ ∈ wordStabilizer g)
    (hinjμ : Injective (markedAction (o := o) hx₀ μ))
    (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (he : IsEmbedding e) (hr : range e ⊆ H₁ ∩ H₂)
    {c : Canon.LayerCollar (Surface.standard g')} {T : Canon.SphereThree ≃ₜ Canon.SphereThree}
    (hV : Canon.IsSideCollar (X := Canon.orientedSphereThree.carrier)
      (Canon.toSphereThree ∘ c.toFun) (T '' H₂ᶜ))
    {θ : Surface.standard g' ≃ₜ ↥(H₁ ∩ H₂)}
    (h0 : ∀ p, Canon.toSphereThree (c.toFun (p, 0)) = T (θ p))
    {i : C(S, Surface.standard g')} (hi : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i) (hinj : Injective i)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x))
    (hiso : ∀ f : S ≃ₜ S, (∀ s ∈ TopManifold.boundary 2 S, f s = s) →
      ∀ ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂),
        ⇑ψ = extendFun (fun s => ⟨e s, hr (mem_range_self s)⟩) f →
          ∃ Ψ : unitInterval → (↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)),
            Continuous (fun p : unitInterval × ↥(H₁ ∩ H₂) => Ψ p.1 p.2) ∧ (∀ y, Ψ 1 y = y) ∧
            ∀ y, θ (extendFun i f y) = Ψ 0 (ψ (θ y))) :
    ∃ τ : ℤˣ, IsSeifertForm ((τ : ℤ) • markedForm i μ c) ∧
      ∀ (φ : torelliGroup o) (k : ZMod 2),
        (markedAction hx₀ μ (φ : Mod o (∅ : Set S)), k) ∈
            spinValues ((τ : ℤ) • markedForm i μ c) →
          IsBirmanCraggsValue o H₁ H₂ e φ k := by
  have := hS.pathConnectedSpace
  have : Nonempty (Surface.standard g') := ⟨i x₀⟩
  have := h.compactSpace
  have : CompactSpace ↥(H₁ ∩ H₂) :=
    isCompact_iff_compactSpace.1 (h.isClosed_fst.inter h.isClosed_snd).isCompact
  have : CompactSpace (Surface.standard g') := θ.symm.compactSpace
  obtain ⟨R, hR⟩ := B.exists_bandSystem hi hinj hbij honto
  obtain ⟨τ, hτ, hsign⟩ := R.exists_sign c htr (B.exists_markedFamily_ne_zero hi hinj hbij)
  refine ⟨τ, hτ, fun φ k ⟨w, hw, hwa, hwr⟩ => ?_⟩
  obtain rfl := hwr
  obtain ⟨f, hf, hf'⟩ := exists_toDiffeomorph_eq_extendFun hinj R.band w
    fun l hl => hR l (hw l hl).1
  have hfφ : (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ := hinjμ (hf.trans hwa)
  have hfT : (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o := hfφ.symm ▸ φ.2
  obtain ⟨ψ, hψe, hψo⟩ := exists_extension o hS h he hr f
  have hψ : ⇑ψ = extendFun (fun s => (⟨e s, hr (mem_range_self s)⟩ : ↥(H₁ ∩ H₂)))
      (f : S ≃ₜ S) := funext fun y => by
    have hinj' : Injective fun s => (⟨e s, hr (mem_range_self s)⟩ : ↥(H₁ ∩ H₂)) := fun a b hab =>
      he.injective (congrArg Subtype.val hab)
    by_cases hy : (y : Canon.SphereThree) ∈ range e
    · obtain ⟨s, hs⟩ := hy
      obtain rfl : y = ⟨e s, hr (mem_range_self s)⟩ := Subtype.ext hs.symm
      refine Subtype.ext ((hψe _ s rfl).trans ?_)
      exact (congrArg Subtype.val (extendFun_apply hinj' _ s)).symm
    · rw [extendFun_of_notMem, hψo y hy]
      rintro ⟨s, rfl⟩
      exact hy ⟨s, rfl⟩
  obtain ⟨Ψ, hΨ, hΨ1, hΨ0⟩ := hiso _ (fun s hs => apply_eq_of_mem_boundary o f hs) ψ hψ
  obtain ⟨N, jA, jB, G⟩ := exists_isGlueData_word hV (w.map R.band)
  obtain ⟨hN, hk⟩ := isBirmanCraggsValue_iff_of_isGlueData o hS h he hr hV rfl h0 hfT hψe hψo
    hΨ hΨ1 (fun y => by rw [← hΨ0 y, hf']) G
  have h1 : actMatrix g (wordAut w) = 1 := by
    rw [hwa]
    exact actMatrix_eq_one (Johnson.markedTorelli hx₀ hz φ).2
  rw [← hfφ, hk]
  exact R.isRokhlinInvariantMod2_of_spinWord c hτ hsign hV G hN hw h1

include B in
/-- Every splitting and embedding has a Seifert form whose spin values are the residues. -/
theorem exists_seifertForm (hS : Surface.IsOfType S g 1 0)
    (htr : Torelli.IsPairTransitive g) (hz : ∀ φ : Mod o (∅ : Set S),
      markedAction hx₀ μ φ ∈ wordStabilizer g)
    (hinjμ : Injective (markedAction (o := o) hx₀ μ))
    (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (he : IsEmbedding e) (hr : range e ⊆ H₁ ∩ H₂) :
    ∃ Q : Matrix (Idx g) (Idx g) ℤ, IsSeifertForm Q ∧
      ∀ (φ : torelliGroup o) (k : ZMod 2),
        (markedAction hx₀ μ (φ : Mod o (∅ : Set S)), k) ∈ spinValues Q →
          IsBirmanCraggsValue o H₁ H₂ e φ k := by
  have := hS.compactSpace
  have := h.compactSpace
  have : CompactSpace ↥(H₁ ∩ H₂) :=
    isCompact_iff_compactSpace.1 (h.isClosed_fst.inter h.isClosed_snd).isCompact
  obtain ⟨b⟩ := h.nonempty_homeomorph_inter_standard
  obtain ⟨θ, i, hi, hinj, hbij, hiso⟩ := exists_smoothing hS.isTopologicalManifold b
    (he.codRestrict _ fun s => hr (mem_range_self s))
  obtain ⟨T, c, hV, -, h0⟩ := exists_layerCollar_of_splitting h θ
  obtain ⟨τ, hτ, hval⟩ := B.exists_sign_forall_spinValues hS htr hz hinjμ honto h he hr hV h0
    (i := ⟨i, hi.continuous⟩) hi hinj hbij hiso
  exact ⟨_, hτ, hval⟩

end BaseBand

end StableMappingClass
