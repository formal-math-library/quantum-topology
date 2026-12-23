import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GluingClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlainTube
import Canon.Other.Proofs.TQFT.NonSemisimple.StateSpace

/-!
# A pairing that sees degree cylinders

The class of a decorated cobordism takes values on the paths between its outgoing base points off
the graph. A composite with a degree cylinder, or with any product shifted by a degree, retracts
onto the lower part, so it takes the same values moved by the increments of the degree. The pairing
that is a character of such a value is
multiplied by it under degree cylinders.

## Main results

* `Canon.DecoratedCobordism.IsShiftedProduct`,
  `Canon.DecoratedCobordism.isPathValue_composite_iff`;
* `Canon.PathPairing.pairing`, `Canon.PathPairing.vector_composite`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

namespace RelativeCohomologyOne

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {s : Set X}

/-- The value on a path depends on its points alone, whatever the names of its ends. -/
lemma pathValue_eq_of_forall {p q p' q' : X} {γ : Path p q} {δ : Path p' q'}
    (h : ∀ t, γ t = δ t) (hp : p ∈ s) (hq : q ∈ s) (hp' : p' ∈ s) (hq' : q' ∈ s)
    (c : RelativeCohomologyOne X A s) : pathValue γ hp hq c = pathValue δ hp' hq' c := by
  obtain rfl : p = p' := by rw [← γ.source, h, δ.source]
  obtain rfl : q = q' := by rw [← γ.target, h, δ.target]
  rw [Path.ext (funext h)]

/-- The value on a path that stands still is zero. -/
lemma pathValue_of_forall_eq {p q a : X} {γ : Path p q} (h : ∀ t, γ t = a) (hp : p ∈ s)
    (hq : q ∈ s) (c : RelativeCohomologyOne X A s) : pathValue γ hp hq c = 0 := by
  obtain rfl : p = a := by rw [← γ.source, h]
  obtain rfl : q = p := by rw [← γ.target, h]
  have h0 : ∀ t, γ t = Path.refl q t := h
  rw [pathValue_eq_of_forall h0 hp hq hp hq]
  have := pathValue_trans (Path.refl q) (Path.refl q) hp hp hp c
  rw [Path.refl_trans_refl] at this
  simpa using this

end RelativeCohomologyOne

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r}

/-- A base point of the outgoing surface, off the graph. -/
def topPoint (W : DecoratedCobordism R S) (i : Fin S.numComponents) : W.Complement :=
  W.outPunctured ⟨S.basePoint i, fun ⟨k, hk⟩ ↦ S.point_ne_basePoint k i hk⟩

lemma topPoint_mem (W : DecoratedCobordism R S) (i : Fin S.numComponents) :
    W.topPoint i ∈ (Subtype.val ⁻¹' W.basePoints : Set W.Complement) :=
  W.mapsTo_outPunctured ⟨i, rfl⟩

/-- Some path off the graph between the two outgoing base points has the value `v`. -/
def IsPathValue (W : DecoratedCobordism R S) (i j : Fin S.numComponents)
    (v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  ∃ γ : Path (W.topPoint i) (W.topPoint j),
    RelativeCohomologyOne.pathValue γ (W.topPoint_mem i) (W.topPoint_mem j) W.omega = v

/-- A diffeomorphism gives inverse maps of the complements that respect the outer faces and the
classes. -/
lemma IsDiffeomorphic.exists_complementMaps {M N : DecoratedCobordism R S}
    (h : M.IsDiffeomorphic N) :
    ∃ (f : C(M.Complement, N.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' N.basePoints))
      (k : C(N.Complement, M.Complement))
      (hk : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' M.basePoints)),
      (∀ p, k (f p) = p) ∧
      (∀ (p : M.Complement) y, (p : M.Carrier) = M.bordism.inFace y →
        (f p : N.Carrier) = N.bordism.inFace y) ∧
      (∀ (p : M.Complement) y, (p : M.Carrier) = M.bordism.outFace y →
        (f p : N.Carrier) = N.bordism.outFace y) ∧
      (∀ (q : N.Complement) y, (q : N.Carrier) = N.bordism.inFace y →
        (k q : M.Carrier) = M.bordism.inFace y) ∧
      (∀ (q : N.Complement) y, (q : N.Carrier) = N.bordism.outFace y →
        (k q : M.Carrier) = M.bordism.outFace y) ∧
      RelativeCohomologyOne.map f hf N.omega = M.omega ∧
      RelativeCohomologyOne.map k hk M.omega = N.omega := by
  obtain ⟨-, φ, -, hi, hx, hc, f, hf, hfv, hω⟩ := h
  let k : C(N.Complement, M.Complement) :=
    ⟨fun q ↦ ⟨φ.symm q.1, fun hq ↦ q.2 (hc.image_eq.subset ⟨_, hq, φ.apply_symm_apply _⟩)⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hki : ∀ q : N.Complement, ∀ y, (q : N.Carrier) = N.bordism.inFace y →
      (k q : M.Carrier) = M.bordism.inFace y := fun q y e ↦ by
    show φ.symm q.1 = _
    rw [e, ← hi, φ.symm_apply_apply]
  have hko : ∀ q : N.Complement, ∀ y, (q : N.Carrier) = N.bordism.outFace y →
      (k q : M.Carrier) = M.bordism.outFace y := fun q y e ↦ by
    show φ.symm q.1 = _
    rw [e, ← hx, φ.symm_apply_apply]
  have hk : MapsTo k (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' M.basePoints) := by
    rintro q (⟨x, hb, e⟩ | ⟨y, hb, e⟩)
    · exact Or.inl ⟨x, hb, (hki q x e.symm).symm⟩
    · exact Or.inr ⟨y, hb, (hko q y e.symm).symm⟩
  have hfk : f.comp k = ContinuousMap.id _ := ContinuousMap.ext fun q ↦
    Subtype.ext ((hfv (k q)).trans (φ.apply_symm_apply q.1))
  refine ⟨f, hf, k, hk, fun p ↦ Subtype.ext ?_, fun p y e ↦ ?_, fun p y e ↦ ?_, hki, hko, hω, ?_⟩
  · show φ.symm (f p).1 = p.1
    rw [hfv, φ.symm_apply_apply]
  · rw [hfv, e, hi]
  · rw [hfv, e, hx]
  · rw [← hω, RelativeCohomologyOne.map_map]
    exact (RelativeCohomologyOne.map_congr hfk _ (mapsTo_id _) _).trans
      (RelativeCohomologyOne.map_id _)

/-- Values on paths are those of any cobordism into which the first maps compatibly. -/
lemma IsPathValue.map {M N : DecoratedCobordism R S} (f : C(M.Complement, N.Complement))
    (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' N.basePoints))
    (ho : ∀ (p : M.Complement) y, (p : M.Carrier) = M.bordism.outFace y →
      (f p : N.Carrier) = N.bordism.outFace y)
    (hω : RelativeCohomologyOne.map f hf N.omega = M.omega) {i j : Fin S.numComponents}
    {v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : M.IsPathValue i j v) : N.IsPathValue i j v := by
  obtain ⟨γ, rfl⟩ := h
  refine ⟨(γ.map f.continuous).cast (Subtype.ext (ho _ _ rfl)).symm (Subtype.ext (ho _ _ rfl)).symm,
    ?_⟩
  rw [← hω, RelativeCohomologyOne.pathValue_map]
  refine RelativeCohomologyOne.pathValue_eq_of_forall ?_ _ _ _ _ _
  exact fun _ ↦ rfl

lemma IsDiffeomorphic.isPathValue_iff {M N : DecoratedCobordism R S} (h : M.IsDiffeomorphic N)
    {i j : Fin S.numComponents} {v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    M.IsPathValue i j v ↔ N.IsPathValue i j v := by
  obtain ⟨f, hf, k, hk, -, -, hfo, -, hko, hω, hω'⟩ := h.exists_complementMaps
  exact ⟨IsPathValue.map f hf hfo hω, IsPathValue.map k hk hko hω'⟩

/-- As topological pair with class, `M` is the product of `S` with the interval shifted by `ϕ`:
what a degree cylinder keeps after its weight and framings are forgotten. -/
def IsShiftedProduct (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M : DecoratedCobordism S S) : Prop :=
  ∃ ψ : M.Carrier ≃ₜ S.surface.carrier × Icc (0 : ℝ) 1,
    (∀ x, ψ (M.bordism.inFace x) = (x, 0)) ∧ (∀ y, ψ (M.bordism.outFace y) = (y, 1)) ∧
    ψ '' M.graph.image =
      (Prod.fst : S.surface.carrier × Icc (0 : ℝ) 1 → S.surface.carrier) ⁻¹' S.points ∧
    ∃ (π : C(M.Complement, S.Punctured))
      (hπ : MapsTo π (Subtype.val ⁻¹' M.basePoints) S.baseSet)
      (g : LocallyConstant ↥(Subtype.val ⁻¹' M.basePoints : Set M.Complement)
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))),
      (∀ p, (π p : S.surface.carrier) = (ψ p.1).1) ∧
      (∀ p i, p.1.1 = M.bordism.inFace (S.basePoint i) → g p = 0) ∧
      (∀ p i, p.1.1 = M.bordism.outFace (S.basePoint i) → g p = ϕ i) ∧
      M.omega = RelativeCohomologyOne.map π hπ S.omega + RelativeCohomologyOne.connecting g

/-- A degree cylinder is a shifted product. -/
lemma IsDegreeCylinder.isShiftedProduct {M : DecoratedCobordism S S}
    {ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hM : M.IsDegreeCylinder ϕ) :
    M.IsShiftedProduct ϕ := by
  obtain ⟨ψ, ⟨-, -, -, -, hψi, hψo, hψG, -⟩, π, hπ, g, hπv, hg₀, hg₁, hω⟩ := hM
  refine ⟨ψ.toHomeomorph, fun x ↦ (hψi x).trans ?_, fun y ↦ (hψo y).trans ?_, hψG, π, hπ, g, hπv,
    hg₀, hg₁, hω⟩
  · simp [Bordism.inFace, Bordism.cylinder, Manifold.cylinderCollarBot_zero]
  · simp [Bordism.outFace, Bordism.cylinder, Manifold.cylinderCollarTop_zero]

/-- A composite with a product shifted by `ϕ` has the values on paths of the lower part moved
by the increments of `ϕ`. -/
theorem isPathValue_composite_iff {W U : DecoratedCobordism R S} {M : DecoratedCobordism S S}
    {ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hM : M.IsShiftedProduct ϕ)
    (h : IsComposite W M U) {i j : Fin S.numComponents}
    {v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    U.IsPathValue i j (v + (ϕ j - ϕ i)) ↔ W.IsPathValue i j v := by
  classical
  obtain ⟨N₁, N₂, N, hW, hM₂, hU, -, j₁, j₂, ⟨hc₁, hi₁, -, -⟩, ⟨hc₂, hi₂, -, -⟩, hu, hn, hseam,
    hin, hout, himg, -, -, c, ⟨f₁, h₁, hf₁, e₁⟩, ⟨f₂, h₂, hf₂, e₂⟩, e₃⟩ := h
  rw [hW.isPathValue_iff, hU.isPathValue_iff]
  obtain ⟨ψ, hψi, hψo, hψG, π, hπ, g, hπv, hg₀, hg₁, hMω⟩ := hM
  obtain ⟨a, -, k, hk, hka, hai, hao, hki, hko, -, hkω⟩ := hM₂.exists_complementMaps
  have hfst : ∀ z : N₂.Complement, ∀ y,
      (z : N₂.Carrier) = N₂.bordism.inFace y ∨ (z : N₂.Carrier) = N₂.bordism.outFace y →
        (π (k z) : S.surface.carrier) = y := by
    rintro z y (e | e) <;> rw [hπv]
    · rw [hki z y e, hψi]
    · rw [hko z y e, hψo]
  -- the retraction onto the lower part
  have he₁ := (hc₁.continuous.isClosedEmbedding hi₁)
  have he₂ := (hc₂.continuous.isClosedEmbedding hi₂)
  have hs₁ : ∀ z : N.Complement, (z : N.Carrier) ∈ range j₁ →
      ∃ p : N₁.Complement, j₁ p = z.1 := fun z ⟨p, hp⟩ ↦
    ⟨⟨p, fun h ↦ z.2 (himg.ge (Or.inl ⟨p, h, hp⟩))⟩, hp⟩
  have hs₂ : ∀ z : N.Complement, (z : N.Carrier) ∉ range j₁ →
      ∃ q : N₂.Complement, j₂ q = z.1 := fun z hz ↦ by
    obtain ⟨q, hq⟩ := (hu.ge (mem_univ z.1)).resolve_left hz
    exact ⟨⟨q, fun h ↦ z.2 (himg.ge (Or.inr ⟨q, h, hq⟩))⟩, hq⟩
  let r₀ : N.Complement → N₁.Complement := fun z ↦
    if hz : (z : N.Carrier) ∈ range j₁ then (hs₁ z hz).choose
    else N₁.outPunctured (π (k (hs₂ z hz).choose))
  have hr₁ : ∀ (z : N.Complement) (p : N₁.Complement), j₁ p = z.1 → r₀ z = p := fun z p hp ↦ by
    simp only [r₀, dif_pos (show z.1 ∈ range j₁ from ⟨_, hp⟩)]
    exact Subtype.ext (hi₁ ((hs₁ z ⟨_, hp⟩).choose_spec.trans hp.symm))
  have hr₂ : ∀ (z : N.Complement) (q : N₂.Complement), j₂ q = z.1 →
      r₀ z = N₁.outPunctured (π (k q)) := fun z q hq ↦ by
    by_cases hz : (z : N.Carrier) ∈ range j₁
    · obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hn.le ⟨hz, _, hq⟩
      have hyp : N₁.bordism.outFace y ∉ N₁.graph.image := fun h ↦
        z.2 (himg.ge (Or.inl ⟨_, h, hy⟩))
      rw [hr₁ z ⟨_, hyp⟩ hy]
      refine Subtype.ext (congrArg N₁.bordism.outFace (hfst q y (Or.inl ?_)).symm)
      exact hi₂ (hq.trans (hy.symm.trans (hseam y)))
    · simp only [r₀, dif_neg hz]
      rw [show (hs₂ z hz).choose = q from Subtype.ext (hi₂ ((hs₂ z hz).choose_spec.trans hq.symm))]
  have hcont : Continuous r₀ := by
    let A : Set N.Complement := Subtype.val ⁻¹' range j₁
    let B : Set N.Complement := Subtype.val ⁻¹' range j₂
    have hA : IsClosed A := he₁.isClosed_range.preimage continuous_subtype_val
    have hB : IsClosed B := he₂.isClosed_range.preimage continuous_subtype_val
    have hAc : ContinuousOn r₀ A := by
      rw [continuousOn_iff_continuous_domRestrict]
      choose p hp using fun z : A ↦ hs₁ z.1 z.2
      have hpc : Continuous fun z ↦ (p z : N₁.Carrier) := he₁.isEmbedding.continuous_iff.2
        ((continuous_subtype_val.comp continuous_subtype_val).congr fun z ↦ (hp z).symm)
      exact ((hpc.subtype_mk fun z ↦ (p z).2)).congr fun z ↦ (hr₁ z.1 _ (hp z)).symm
    have hBc : ContinuousOn r₀ B := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hq : ∀ z : B, ∃ q : N₂.Complement, j₂ q = z.1.1 := fun z ↦ by
        obtain ⟨q, hq⟩ := z.2
        exact ⟨⟨q, fun h ↦ z.1.2 (himg.ge (Or.inr ⟨q, h, hq⟩))⟩, hq⟩
      choose q hq using hq
      have hqc : Continuous q := continuous_induced_rng.2 (he₂.isEmbedding.continuous_iff.2
        ((continuous_subtype_val.comp continuous_subtype_val).congr fun z ↦ (hq z).symm))
      exact ((N₁.outPunctured.comp (π.comp k)).continuous.comp hqc).congr
        fun z ↦ (hr₂ z.1 _ (hq z)).symm
    rw [← continuousOn_univ, ← show A ∪ B = univ from eq_univ_of_forall fun z ↦
      hu.ge (mem_univ z.1)]
    exact hAc.union_of_isClosed hBc hA hB
  let ρ : C(N.Complement, N₁.Complement) := ⟨r₀, hcont⟩
  have hρ₁ : ρ.comp f₁ = ContinuousMap.id _ :=
    ContinuousMap.ext fun p ↦ hr₁ _ _ (hf₁ p).symm
  have hρ₂ : ρ.comp f₂ = N₁.outPunctured.comp (π.comp k) :=
    ContinuousMap.ext fun q ↦ hr₂ _ _ (hf₂ q).symm
  have hA₀ : (N.basePoints ∪ j₁ '' (N₁.bordism.outFace '' range S.basePoint)).Finite :=
    N.finite_basePoints.union (((finite_range _).image _).image _)
  have hρ : MapsTo ρ (Subtype.val ⁻¹' (N.basePoints ∪ j₁ '' (N₁.bordism.outFace ''
      range S.basePoint))) (Subtype.val ⁻¹' N₁.basePoints) := by
    rintro z ((⟨x, hx, e⟩ | ⟨y, hy, e⟩) | ⟨_, ⟨y, hy, rfl⟩, e⟩)
    · have hp : N₁.bordism.inFace x ∉ N₁.graph.image := fun h ↦
        z.2 (himg.ge (Or.inl ⟨_, h, (hin x).trans e⟩))
      show (r₀ z).1 ∈ N₁.basePoints
      rw [hr₁ z ⟨_, hp⟩ ((hin x).trans e)]
      exact Or.inl ⟨x, hx, rfl⟩
    · have hq : N₂.bordism.outFace y ∉ N₂.graph.image := fun h ↦
        z.2 (himg.ge (Or.inr ⟨_, h, (hout y).trans e⟩))
      show (r₀ z).1 ∈ N₁.basePoints
      rw [hr₂ z ⟨_, hq⟩ ((hout y).trans e)]
      exact Or.inr ⟨y, hy, congrArg N₁.bordism.outFace (hfst _ y (Or.inr rfl)).symm⟩
    · have hp : N₁.bordism.outFace y ∉ N₁.graph.image := fun h ↦
        z.2 (himg.ge (Or.inl ⟨_, h, e⟩))
      show (r₀ z).1 ∈ N₁.basePoints
      rw [hr₁ z ⟨_, hp⟩ e]
      exact Or.inr ⟨y, hy, rfl⟩
  have hmid : ∀ y, N.topDegree ϕ (j₁ (N₁.bordism.outFace y)) = 0 := fun y ↦
    N.topDegree_of_forall_ne ϕ fun z e ↦
      N₂.bordism.inFace_ne_outFace y z (hi₂ ((hseam y).symm.trans (e.symm.trans (hout z).symm)))
  have hc : c = RelativeCohomologyOne.map ρ hρ N₁.omega +
      RelativeCohomologyOne.connecting (N.topFunction ϕ hA₀) := by
    refine eq_of_restrict_halves hc₁.continuous hi₁ hc₂.continuous hi₂ hu hn hseam hin hout himg
      c _ f₁ hf₁ h₁ f₂ hf₂ h₂ ?_ ?_
    · rw [e₁, map_add, RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_congr hρ₁ _
        (mapsTo_id _), RelativeCohomologyOne.map_id,
        RelativeCohomologyOne.map_connecting_eq_zero_of_extension f₁ h₁ _
          (LocallyConstant.const _ 0) fun p hp ↦ ?_]
      · exact (add_zero N₁.omega).symm
      show N.topDegree ϕ (f₁ p).1 = 0
      rw [hf₁]
      rcases hp with ⟨x, -, hx⟩ | ⟨y, -, hy⟩
      · rw [← hx, hin, topDegree_inFace]
      · rw [← hy, hmid]
    · have hπk : MapsTo (π.comp k) (Subtype.val ⁻¹' N₂.basePoints) S.baseSet := hπ.comp hk
      rw [e₂, map_add, RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_congr hρ₂ _
        (N₁.mapsTo_outPunctured.comp hπk), ← RelativeCohomologyOne.map_map _ hπk N₁.outPunctured
          N₁.mapsTo_outPunctured, N₁.map_outPunctured_omega, ← hkω, hMω, map_add,
        RelativeCohomologyOne.map_map]
      refine congrArg₂ (· + ·) rfl (sub_eq_zero.1 ?_)
      rw [RelativeCohomologyOne.map_connecting_eq f₂ h₂ _
          ((N.topFunction ϕ hA₀).comap ⟨fun q ↦ ⟨f₂ q.1, h₂ q.2⟩, by fun_prop⟩) fun _ _ ↦ rfl,
        RelativeCohomologyOne.map_connecting_eq k hk _
          ((N.topFunction ϕ hA₀).comap ⟨fun q ↦ ⟨f₂ q.1, h₂ q.2⟩, by fun_prop⟩) fun q hq ↦ ?_,
        sub_self]
      show g ⟨k q, hk hq⟩ = N.topDegree ϕ (f₂ q).1
      rw [hf₂]
      rcases hq with ⟨_, ⟨a, rfl⟩, e⟩ | ⟨_, ⟨b, rfl⟩, e⟩
      · rw [hg₀ _ a (hki q _ e.symm), ← e, ← hseam, hmid]
      · rw [hg₁ _ b (hko q _ e.symm), ← e, hout, topDegree_outFace, S.componentDegree_basePoint]
  have hρtop : ∀ l, ρ (N.topPoint l) = N₁.topPoint l := fun l ↦ by
    have hq : N₂.bordism.outFace (S.basePoint l) ∉ N₂.graph.image :=
      N₂.outFace_notMem_image fun ⟨m, hm⟩ ↦ S.point_ne_basePoint m l hm
    refine (hr₂ _ ⟨_, hq⟩ (hout _)).trans ?_
    exact Subtype.ext (congrArg N₁.bordism.outFace (hfst _ _ (Or.inr rfl)))
  have hval : ∀ γ : Path (N.topPoint i) (N.topPoint j),
      RelativeCohomologyOne.pathValue γ (N.topPoint_mem i) (N.topPoint_mem j) N.omega =
        RelativeCohomologyOne.pathValue ((γ.map ρ.continuous).cast (hρtop i).symm (hρtop j).symm)
          (N₁.topPoint_mem i) (N₁.topPoint_mem j) N₁.omega + (ϕ j - ϕ i) := fun γ ↦ by
    rw [← e₃]
    refine (RelativeCohomologyOne.pathValue_map _ _ γ _ _ c).trans ?_
    rw [hc, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (RelativeCohomologyOne.pathValue_map _ _ _ _ _ N₁.omega).trans ?_
      refine RelativeCohomologyOne.pathValue_eq_of_forall ?_ _ _ _ _ _
      exact fun _ ↦ rfl
    · refine (PlainTube.pathValue_connecting _ _ _ _).trans (congrArg₂ (· - ·) ?_ ?_) <;>
      · show N.topDegree ϕ (N.bordism.outFace _) = _
        rw [topDegree_outFace, S.componentDegree_basePoint]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨_, add_right_cancel ((hval γ).symm.trans hγ)⟩
  · rintro ⟨γ, rfl⟩
    -- the vertical path above a base point
    have hb : ∀ l, ∃ α : Path (f₁ (N₁.topPoint l)) (N.topPoint l),
        ∀ t, ρ (α t) = N₁.topPoint l := fun l ↦ by
      have hmem : ∀ t : Icc (0 : ℝ) 1,
          ψ.symm ((S.basePoint l, t) : S.surface.carrier × Icc (0 : ℝ) 1) ∉ M.graph.image :=
        fun t ht ↦ by
          obtain ⟨m, hm⟩ := hψG.subset ⟨_, ht, ψ.apply_symm_apply _⟩
          exact S.point_ne_basePoint m l hm
      let vert : C(I, N₂.Complement) := a.comp
        ⟨fun t : Icc (0 : ℝ) 1 ↦ ⟨_, hmem t⟩, (ψ.symm.continuous.comp
          (continuous_const.prodMk continuous_id)).subtype_mk _⟩
      refine ⟨⟨f₂.comp vert, Subtype.ext ?_, Subtype.ext ?_⟩, fun t ↦ ?_⟩
      · refine (hf₂ _).trans (Eq.trans ?_ ((hf₁ _).trans (hseam _)).symm)
        refine congrArg j₂ (hai _ _ ?_)
        exact ψ.injective ((ψ.apply_symm_apply _).trans ((hψi _).trans (by simp)).symm)
      · refine (hf₂ _).trans (Eq.trans ?_ (hout _))
        refine congrArg j₂ (hao _ _ ?_)
        exact ψ.injective ((ψ.apply_symm_apply _).trans ((hψo _).trans (by simp)).symm)
      · refine (hr₂ _ (vert t) (hf₂ _).symm).trans (Subtype.ext (congrArg N₁.bordism.outFace ?_))
        show (π (k (a _)) : S.surface.carrier) = S.basePoint l
        rw [hka, hπv]
        exact congrArg Prod.fst (ψ.apply_symm_apply _)
    obtain ⟨α, hα⟩ := hb i
    obtain ⟨β, hβ⟩ := hb j
    refine ⟨(α.symm.trans (γ.map f₁.continuous)).trans β, ?_⟩
    rw [hval]
    refine congrArg (· + _) ?_
    let αh : Path (N₁.topPoint i) (N₁.topPoint i) :=
      ⟨⟨fun _ ↦ N₁.topPoint i, continuous_const⟩, rfl, rfl⟩
    let βh : Path (N₁.topPoint j) (N₁.topPoint j) :=
      ⟨⟨fun _ ↦ N₁.topPoint j, continuous_const⟩, rfl, rfl⟩
    refine (RelativeCohomologyOne.pathValue_eq_of_forall (δ := (αh.trans γ).trans βh) (fun t ↦ ?_)
      _ _ (N₁.topPoint_mem i) (N₁.topPoint_mem j) _).trans ?_
    · show ρ (((α.symm.trans (γ.map f₁.continuous)).trans β) t) = ((αh.trans γ).trans βh) t
      simp only [Path.trans_apply]
      split_ifs
      · exact hα _
      · exact DFunLike.congr_fun hρ₁ _
      · exact hβ _
    · rw [RelativeCohomologyOne.pathValue_trans _ _ _ (N₁.topPoint_mem j),
        RelativeCohomologyOne.pathValue_trans _ _ _ (N₁.topPoint_mem i),
        RelativeCohomologyOne.pathValue_of_forall_eq (γ := αh) fun _ ↦ rfl,
        RelativeCohomologyOne.pathValue_of_forall_eq (γ := βh) fun _ ↦ rfl, zero_add, add_zero]

end DecoratedCobordism

namespace PathPairing

variable (r : ℕ) [r.AtLeastTwo]

/-- The character `q ^ (2 r' v)` of a value modulo two. -/
def character (v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : ℂ := qPow r (2 * halfOrder r * v.out)

variable {r}

lemma character_mk (a : ℂ) : character r (QuotientAddGroup.mk a) = qPow r (2 * halfOrder r * a) :=
    by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk a :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))))
  have h1 : qPow r (2 * halfOrder r * (k • (2 : ℂ))) = 1 := by
    refine (qPow_eq_one_iff (r := r) (by have : 2 ≤ r := Nat.AtLeastTwo.prop; omega)).2 ?_
    rw [halfOrder]
    by_cases h : Even r
    · obtain ⟨m, hm⟩ := h
      refine ⟨k, ?_⟩
      rw [if_pos ⟨m, hm⟩, hm, show (m + m) / 2 = m by omega, zsmul_eq_mul]
      push_cast
      ring
    · refine ⟨2 * k, ?_⟩
      rw [if_neg h, zsmul_eq_mul]
      push_cast
      ring
  rw [character]
  set b := (QuotientAddGroup.mk a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)).out
  rw [show a = b + k • (2 : ℂ) by rw [hk]; ring, mul_add, qPow_add, h1, mul_one]

lemma character_add_mk (v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (a : ℂ) :
    character r (v + QuotientAddGroup.mk a) =
      character r v * qPow r (2 * halfOrder r * a) := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective v
  rw [← QuotientAddGroup.mk_add, character_mk, character_mk, mul_add, qPow_add]

open Classical in
/-- The character of the values on the paths from one outgoing base point to another, where it is
one number, and zero otherwise. -/
def pathCharacter {R S : DecoratedSurface r} (W : DecoratedCobordism R S)
    (i j : Fin S.numComponents) : ℂ :=
  if h : ∃ z, (∃ v, W.IsPathValue i j v) ∧ ∀ v, W.IsPathValue i j v → character r v = z then
    h.choose
  else 0

lemma pathCharacter_eq {R S : DecoratedSurface r} {W : DecoratedCobordism R S}
    {i j : Fin S.numComponents} {z : ℂ} (h₀ : ∃ v, W.IsPathValue i j v)
    (h : ∀ v, W.IsPathValue i j v → character r v = z) : pathCharacter W i j = z := by
  have he : ∃ z, (∃ v, W.IsPathValue i j v) ∧ ∀ v, W.IsPathValue i j v → character r v = z :=
    ⟨z, h₀, h⟩
  obtain ⟨v, hv⟩ := h₀
  rw [pathCharacter, dif_pos he, ← he.choose_spec.2 v hv, h v hv]

/-- A shifted product multiplies the character by that of its increment. -/
theorem pathCharacter_composite {R S : DecoratedSurface r} {W U : DecoratedCobordism R S}
    {M : DecoratedCobordism S S} {ϕ : Fin S.numComponents → ℂ}
    (hM : M.IsShiftedProduct fun l ↦ QuotientAddGroup.mk (ϕ l))
    (h : DecoratedCobordism.IsComposite W M U) (i j : Fin S.numComponents) :
    pathCharacter U i j = qPow r (2 * halfOrder r * (ϕ j - ϕ i)) * pathCharacter W i j := by
  have hiff := fun v ↦ DecoratedCobordism.isPathValue_composite_iff hM h (i := i) (j := j) (v := v)
  simp only [← QuotientAddGroup.mk_sub] at hiff
  by_cases hz : ∃ z, (∃ v, W.IsPathValue i j v) ∧ ∀ v, W.IsPathValue i j v → character r v = z
  · obtain ⟨z, ⟨v, hv⟩, hall⟩ := hz
    rw [pathCharacter_eq ⟨v, hv⟩ hall]
    refine pathCharacter_eq ⟨_, (hiff v).2 hv⟩ fun u hu ↦ ?_
    obtain ⟨w, rfl⟩ : ∃ w, u = w + QuotientAddGroup.mk (ϕ j - ϕ i) :=
      ⟨u - QuotientAddGroup.mk (ϕ j - ϕ i), (sub_add_cancel _ _).symm⟩
    rw [character_add_mk, hall w ((hiff w).1 hu), mul_comm]
  · rw [show pathCharacter W i j = 0 from dif_neg hz, mul_zero]
    refine dif_neg fun ⟨z, ⟨u, hu⟩, hall⟩ ↦
      hz ⟨z / qPow r (2 * halfOrder r * (ϕ j - ϕ i)), ?_, fun v hv ↦ ?_⟩
    · refine ⟨u - QuotientAddGroup.mk (ϕ j - ϕ i), (hiff _).1 ?_⟩
      rwa [sub_add_cancel]
    · rw [eq_div_iff (qPow_ne_zero r _), ← character_add_mk]
      exact hall _ ((hiff v).2 hv)

variable (r)

/-- The pairing that is, on surfaces of two or more components, the character of the values of
the state on the paths between the first two base points. -/
def pairing : StatePairing r := fun S _ W ↦
  if h : 2 ≤ S.numComponents then pathCharacter W ⟨0, by omega⟩ ⟨1, by omega⟩ else 0

variable {r}

/-- For that pairing a shifted product multiplies every state by one factor. -/
theorem vector_composite {S : DecoratedSurface r} (h2 : 2 ≤ S.numComponents)
    {W U : DecoratedCobordism (DecoratedSurface.empty r) S} {M : DecoratedCobordism S S}
    {ϕ : Fin S.numComponents → ℂ} (hM : M.IsShiftedProduct fun l ↦ QuotientAddGroup.mk (ϕ l))
    (h : DecoratedCobordism.IsComposite W M U) :
    universalSpace.vector (pairing r S) U =
      qPow r (2 * halfOrder r * (ϕ ⟨1, by omega⟩ - ϕ ⟨0, by omega⟩)) •
        universalSpace.vector (pairing r S) W := by
  refine universalSpace.ext_evaluate fun N ↦ ?_
  rw [map_smul, universalSpace.evaluate_vector, universalSpace.evaluate_vector, smul_eq_mul]
  simp only [pairing, dif_pos h2]
  exact pathCharacter_composite hM h _ _

/-- So the map of a degree cylinder is that multiple of the identity. -/
theorem isStateSpaceMap_degreeCylinder {S : DecoratedSurface r} (h2 : 2 ≤ S.numComponents)
    (ϕ : Fin S.numComponents → ℂ) :
    IsStateSpaceMap (pairing r) (S.degreeCylinder fun l ↦ QuotientAddGroup.mk (ϕ l))
      (qPow r (2 * halfOrder r * (ϕ ⟨1, by omega⟩ - ϕ ⟨0, by omega⟩)) • LinearMap.id) :=
  fun W ↦ ⟨⟨_, DecoratedCobordism.isComposite_degreeCylinder W _⟩, fun _ hU ↦
    (vector_composite h2 (S.isDegreeCylinder_degreeCylinder _).isShiftedProduct hU).symm⟩

end PathPairing

end Canon

end
