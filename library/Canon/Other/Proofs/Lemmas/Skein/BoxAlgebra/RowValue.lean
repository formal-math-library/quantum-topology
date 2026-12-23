import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Assoc
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatPairing
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Realisation

/-!
# The Temperley–Lieb algebra at a flat row

In the skein module of an interval bundle over a field in which the loop value is not zero, a flat
row carries a linear map from the Temperley–Lieb algebra that sends each matching to the links
that realise it, divided by their loop values. The elements that a linear map of the skein module
kills in every such place form a two-sided ideal, closed under juxtaposition with straight
strands.

## Main definitions

* `Canon.Skein.BoxAlgebra.IsRowValue`
* `Canon.Skein.BoxAlgebra.killed`

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_isRowValue`
* `Canon.Skein.BoxAlgebra.mul_mem_killed_left`, `mul_mem_killed_right`
* `Canon.Skein.BoxAlgebra.tensorHom_id_mem_killed`
* `Canon.Skein.BoxAlgebra.mem_killed_of_div`
-/

noncomputable section

open Set Function Bundle Module CategoryTheory
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling TL

lemma cast_tensor_cast {n n' m : ℕ} (a : n = n') (h : n' + m = n + m) (D : PlanarMatching n n) :
    ((D.cast a a).tensor (PlanarMatching.id m)).cast h h = D.tensor (PlanarMatching.id m) := by
  subst a
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {K : Type*} [Field K] {A : Kˣ} {δ : K}
  {W W' : FibreWindow I o p} {C C' : Set (TangentBundle J M)} {N : ℕ} {x : Fin N → ℝ}

/-- The linear map sends each matching to the links that realise it, up to their loop values. -/
def IsRowValue (W : FibreWindow I o p) (C : Set (TangentBundle J M)) (x : Fin N → ℝ)
    (val : TemperleyLieb δ N →ₗ[K] SkeinModule o K A) : Prop :=
  ∀ D c L, Realises W C x D c L → SkeinModule.mk o K A L = δ ^ c • val (diagram δ D)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Two values with realisations in common agree. -/
theorem IsRowValue.unique (hδ : δ ≠ 0) {x' : Fin N → ℝ}
    {val val' : TemperleyLieb δ N →ₗ[K] SkeinModule o K A} (h : IsRowValue W C x val)
    (h' : IsRowValue W' C' x' val')
    (hex : ∀ D, ∃ c L, Realises W C x D c L ∧ Realises W' C' x' D c L) : val = val' := by
  refine (basis δ N N).ext fun D => ?_
  obtain ⟨c, L, hL, hL'⟩ := hex D
  rw [basis_apply]
  exact smul_right_injective _ (pow_ne_zero c hδ) ((h D c L hL).symm.trans (h' D c L hL'))

variable {V : Type*} [AddCommGroup V] [Module K V]

variable (I p δ) in
/-- The elements whose values the linear map kills at every flat row at the positions `x`. -/
def killed (q : SkeinModule o K A →ₗ[K] V) (x : Fin N → ℝ) :
    Submodule K (TemperleyLieb δ N) :=
  ⨅ (W : FibreWindow I o p) (C : Set (TangentBundle J M))
    (val : TemperleyLieb δ N →ₗ[K] SkeinModule o K A) (_ : IsFlatRow W C x)
    (_ : IsRowValue W C x val), LinearMap.ker (q ∘ₗ val)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
lemma mem_killed {q : SkeinModule o K A →ₗ[K] V} {z : TemperleyLieb δ N} :
    z ∈ killed I p δ q x ↔ ∀ (W : FibreWindow I o p) C val,
      IsFlatRow W C x → IsRowValue W C x val → q (val z) = 0 := by
  simp [killed, Submodule.mem_iInf]

variable [T2Space F] [T2Space M] [SecondCountableTopology M] {s : F → M} (hE : finrank ℝ E = 2)
  (hps : IsIntervalBundleWithZeroSection I J p s)
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)

include hE hps hδA hδ

/-- A flat row carries a value. -/
theorem IsFlatRow.exists_isRowValue (h : IsFlatRow W C x) :
    ∃ val : TemperleyLieb δ N →ₗ[K] SkeinModule o K A, IsRowValue W C x val := by
  choose c L hL using h.exists_realises hps.isLineFibred
  refine ⟨(basis δ N N).constr K fun D => (δ ^ c D)⁻¹ • SkeinModule.mk o K A (L D),
    fun D c' L' hL' => ?_⟩
  rw [← basis_apply, Module.Basis.constr_basis, smul_smul]
  have e := Realises.pow_smul_mk (R := K) (A := A) hE hps h (hL D) hL'
  rw [← hδA] at e
  rw [mul_comm, mul_smul, e, inv_smul_smul₀ (pow_ne_zero _ hδ)]

variable {q : SkeinModule o K A →ₗ[K] V} {z : TemperleyLieb δ N}

/-- What is killed stays killed with anything below it. -/
theorem mul_mem_killed_right (hz : z ∈ killed I p δ q x) (w : TemperleyLieb δ N) :
    z * w ∈ killed I p δ q x := by
  change w ≫ z ∈ killed I p δ q x
  induction w using hom_induction with
  | h0 => simp
  | hadd f g hf hg => rw [Preadditive.add_comp]; exact Submodule.add_mem _ hf hg
  | hsingle D a =>
    rw [Linear.smul_comp]
    refine Submodule.smul_mem _ _ (mem_killed.2 fun W C val hC hval => ?_)
    obtain ⟨W₁, C₁, hC₁, hstack⟩ := hC.exists_stack_above hps.isLineFibred
    obtain ⟨c₁, L₁, hL₁⟩ := hC₁.exists_realises hps.isLineFibred D
    obtain ⟨W₂, C₂, hC₂, hstack₂⟩ := hstack D c₁ L₁ hL₁
    obtain ⟨val₂, hval₂⟩ := hC₂.exists_isRowValue (A := A) hE hps hδA hδ
    have e : val₂ = δ ^ c₁ • val ∘ₗ Linear.leftComp K _ (diagram δ D) :=
        (basis δ N N).ext fun G => by
      obtain ⟨c₂, L₂, hL₂⟩ := hC₂.exists_realises hps.isLineFibred G
      have h1 := (hval₂ G c₂ L₂ hL₂).symm.trans (hval _ _ L₂ (hstack₂ G c₂ L₂ hL₂))
      rw [basis_apply]
      refine smul_right_injective _ (pow_ne_zero c₂ hδ) ?_
      show δ ^ c₂ • val₂ (diagram δ G) = δ ^ c₂ • δ ^ c₁ • val (diagram δ D ≫ diagram δ G)
      rw [h1, diagram_comp, map_smul, smul_smul, smul_smul]
      congr 1
      ring
    have h0 := mem_killed.1 hz W₂ C₂ val₂ hC₂ hval₂
    rw [e, LinearMap.smul_apply, LinearMap.comp_apply, map_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hδ)

/-- What is killed stays killed with anything above it. -/
theorem mul_mem_killed_left (hz : z ∈ killed I p δ q x) (w : TemperleyLieb δ N) :
    w * z ∈ killed I p δ q x := by
  change z ≫ w ∈ killed I p δ q x
  induction w using hom_induction with
  | h0 => simp
  | hadd f g hf hg => rw [Preadditive.comp_add]; exact Submodule.add_mem _ hf hg
  | hsingle D a =>
    rw [Linear.comp_smul]
    refine Submodule.smul_mem _ _ (mem_killed.2 fun W C val hC hval => ?_)
    obtain ⟨W₂, C₂, hC₂, hstack⟩ := hC.exists_stack_below hps.isLineFibred
    obtain ⟨c₂, L₂, hL₂⟩ := hC₂.exists_realises hps.isLineFibred D
    obtain ⟨W₁, C₁, hC₁, hstack₁⟩ := hstack D c₂ L₂ hL₂
    obtain ⟨val₁, hval₁⟩ := hC₁.exists_isRowValue (A := A) hE hps hδA hδ
    have e : val₁ = δ ^ c₂ • val ∘ₗ Linear.rightComp K _ (diagram δ D) :=
        (basis δ N N).ext fun G => by
      obtain ⟨c₁, L₁, hL₁⟩ := hC₁.exists_realises hps.isLineFibred G
      have h1 := (hval₁ G c₁ L₁ hL₁).symm.trans (hval _ _ L₁ (hstack₁ G c₁ L₁ hL₁))
      rw [basis_apply]
      refine smul_right_injective _ (pow_ne_zero c₁ hδ) ?_
      show δ ^ c₁ • val₁ (diagram δ G) = δ ^ c₁ • δ ^ c₂ • val (diagram δ G ≫ diagram δ D)
      rw [h1, diagram_comp, map_smul, smul_smul, smul_smul]
      congr 1
      ring
    have h0 := mem_killed.1 hz W₁ C₁ val₁ hC₁ hval₁
    rw [e, LinearMap.smul_apply, LinearMap.comp_apply, map_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hδ)

omit hE hps hδA hδ [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M]
  [SecondCountableTopology M] in
/-- A row with its strands counted otherwise. -/
lemma IsFlatRow.cast {N' : ℕ} (h : N' = N) (hC : IsFlatRow W C x) :
    IsFlatRow W C (x ∘ Fin.cast h) := by
  subst h
  simpa using hC

omit hE hps hδA hδ [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M]
  [SecondCountableTopology M] in
/-- Rows with equal numbers of strands. -/
lemma Realises.cast {N' : ℕ} (h : N = N') {x : Fin N' → ℝ} {D : PlanarMatching N N} {c : ℕ}
    {L : FramedLink J M} (hL : Realises W C (x ∘ Fin.cast h) D c L) :
    Realises W C x (D.cast h h) c L := by
  subst h
  simpa [PlanarMatching.cast] using hL

/-- What is killed at all positions stays killed next to straight strands. -/
theorem tensorHom_id_mem_killed {n m : ℕ} {z : TemperleyLieb δ n}
    (hz : ∀ y, z ∈ killed I p δ q y) (x : Fin (n + m) → ℝ) :
    (End.of (tensorHom δ z.asHom (𝟙 (TLCat.of δ m))) : TemperleyLieb δ (n + m)) ∈
      killed I p δ q x := by
  refine mem_killed.2 fun W C val hC hval => ?_
  have hN : 0 + n + m = n + m := by omega
  have hC' := hC.cast hN
  obtain ⟨f, y, hf, hf', hy, hy', hfy, hrange⟩ := hC'.exists_middle_chart one_pos
  obtain ⟨W', C', hrow, -, -, hbeside⟩ := hC'.exists_beside hps.isLineFibred hf hf' hy hy' hfy
      hrange
  obtain ⟨val', hval'⟩ := hrow.exists_isRowValue (A := A) hE hps hδA hδ
  have e : val' = val ∘ₗ (tensorHomBilin (δ := δ)).flip (𝟙 (TLCat.of δ m)) :=
    (basis δ n n).ext fun D => by
      obtain ⟨c, L, hL⟩ := hrow.exists_realises hps.isLineFibred D
      have h1 := (hval' D c L hL).symm.trans (hval _ c L ((hbeside D c L hL).cast hN))
      rw [basis_apply]
      refine smul_right_injective _ (pow_ne_zero c hδ) (h1.trans ?_)
      rw [LinearMap.comp_apply, LinearMap.flip_apply, ← diagram_id, tensorHomBilin_diagram,
        PlanarMatching.id_zero_tensor]
      congr 3
      exact cast_tensor_cast _ _ _
  have h0 := mem_killed.1 (hz y) W' C' val' hrow hval'
  rw [e, LinearMap.comp_apply, LinearMap.flip_apply, ← tensorHom_eq] at h0
  exact h0

/-- Positions may be drawn together: what is killed at the shrunk positions is killed. -/
theorem mem_killed_of_div {t : ℝ} (ht : 1 ≤ t)
    (hz : z ∈ killed I p δ q fun i => x i / t) : z ∈ killed I p δ q x := by
  refine mem_killed.2 fun W C val hC hval => ?_
  have ht0 : 0 < t := one_pos.trans_le ht
  have hp := hps.isLineFibred
  obtain ⟨L₀, hr₀, h₀, hC₀⟩ := hC.exists_isFlatOver hp
  obtain ⟨W', hW'⟩ := exists_isSubWindow W (f := fun u => t * u) (g := id) (by fun_prop) contDiff_id
    (fun u => by simpa using ht0) fun u => by simp
  have hmono : StrictMono fun u : ℝ => t * u := fun a b hab => mul_lt_mul_of_pos_left hab ht0
  have hsub := h₀.sub hW'
  rw [show Prod.map (fun u => t * u) id ⁻¹' rowLines x = rowLines (fun i => x i / t) by
    ext z; simp [rowLines, eq_div_iff ht0.ne', mul_comm]] at hsub
  have hrow := hsub.isFlatRow hr₀ (fun i => by
    rw [abs_div, abs_of_pos ht0, div_lt_one ht0]; exact (hC.abs_lt i).trans_le ht)
    fun i j hij => div_lt_div_of_pos_right (hC.strictMono hij) ht0
  obtain ⟨val', hval'⟩ := hrow.exists_isRowValue (A := A) hE hps hδA hδ
  have hbox : W.space '' modelBox ⊆ W'.space '' modelBox := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨!₂[v 0 / t, v 1, v 2], fun i => ?_, ?_⟩
    · fin_cases i
      · show |v 0 / t| < 1
        rw [abs_div, abs_of_pos ht0, div_lt_one ht0]; exact (hv 0).trans_le ht
      exacts [hv 1, hv 2]
    · rw [hW'.space, comp_apply]
      congr 1
      ext i
      fin_cases i <;> simp [verticalShear, Canon.planeProj, mul_div_cancel₀ _ ht0.ne']
  have hout : ∀ L : FramedLink J M, outsideBox W L = C →
      outsideBox W' L = {a ∈ C | a.proj ∉ W'.space '' modelBox} := fun L hL => by
    rw [← hL]
    ext a
    exact ⟨fun ha => ⟨⟨ha.1, fun hb => ha.2 (hbox hb)⟩, ha.2⟩, fun ha => ⟨ha.1.1, ha.2⟩⟩
  have e : val = val' := hval.unique hδ hval' fun D => by
    obtain ⟨c, L, hL⟩ := hC.exists_realises hp D
    refine ⟨c, L, hL, ?_⟩
    obtain ⟨T, hT, hTw, hS, hCL⟩ := hL.exists_isFlatOver hp hC
    refine (hS.sub hW').realises (T := Prod.map (· / t) id '' T)
      (hT.image ((continuous_id.div_const t).prodMap continuous_id)
        (Injective.prodMap (fun a b e => (div_left_inj' ht0.ne').1 e) injective_id)
        (fun _ => rfl) (fun _ => rfl) fun v hv => ⟨hv, id, id⟩) ?_ (fun v hv => ?_)
      (by rw [hout L hCL, hout L₀ hC₀])
    · rintro _ ⟨v, hv, rfl⟩
      show |v.1 / t| < 1
      rw [abs_div, abs_of_pos ht0, div_lt_one ht0]; exact (hTw v hv).trans_le ht
    · constructor
      · rintro (h | h)
        · exact ⟨_, h, Prod.ext (by simp [ht0.ne']) rfl⟩
        · exact absurd hv.2 (not_lt.2 h.1)
      · rintro ⟨w, hw, rfl⟩
        refine .inl ?_
        simpa [Prod.map, mul_div_cancel₀ _ ht0.ne'] using hw
  rw [e]
  exact mem_killed.1 hz W' _ val' hrow hval'

end Canon.Skein.BoxAlgebra
