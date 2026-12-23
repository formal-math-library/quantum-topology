import Canon.Topology.Category.CompactlyGenerated.Closed
import Canon.Topology.Category.CompactlyGenerated.Pointed

universe u

namespace KTop

open CategoryTheory Topology

/-- The diagonal `{(x, x)}` of the k-product `k(X × X)`.
Auxiliary, ours; shelf not searched for a defining passage. -/
def diag (X : KTop.{u}) : Set (Pr X X) := {z | (fromP z).1 = (fromP z).2}

/-- In a weak Hausdorff space, the image of a closed set of a compact Hausdorff space under a
continuous map is closed (the closed set is itself compact Hausdorff). -/
theorem isClosed_image_of_wh {X : Type u} [TopologicalSpace X] [WeakHausdorffSpace.{u} X]
    (K : CompHaus.{u}) (g : C(K, X)) {F : Set K} (hF : IsClosed F) : IsClosed (g '' F) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  have h := WeakHausdorffSpace.isClosed_range (X := X) (CompHaus.of F)
    (g.comp ⟨Subtype.val, continuous_subtype_val⟩)
  have e : Set.range (g.comp ⟨Subtype.val, continuous_subtype_val⟩ : CompHaus.of F → X) =
      g '' F := by
    ext x
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  exact e ▸ h

/-- In a weak Hausdorff space every point is closed (it is the image of the one-point space). -/
theorem isClosed_singleton_of_wh {X : Type u} [TopologicalSpace X] [WeakHausdorffSpace.{u} X]
    (x : X) : IsClosed ({x} : Set X) := by
  have h := WeakHausdorffSpace.isClosed_range (X := X) (CompHaus.of PUnit.{u + 1})
    (ContinuousMap.const _ x)
  have e : Set.range (ContinuousMap.const (CompHaus.of PUnit.{u + 1}) x) = {x} :=
    Set.ext fun _ ↦ ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨PUnit.unit, hy.symm⟩⟩
  exact e ▸ h

/-- Into a weak Hausdorff space, two maps out of a compact Hausdorff space agree on a closed
set. -/
theorem isClosed_eq_of_wh {X : Type u} [TopologicalSpace X] [WeakHausdorffSpace.{u} X]
    (K : CompHaus.{u}) (g h : C(K, X)) : IsClosed {k | g k = h k} := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun m hm ↦ ?_)
  obtain ⟨U, V, hUo, hVo, hU, hV, hUV⟩ := normal_separation
    ((isClosed_singleton_of_wh (g m)).preimage g.continuous)
    ((isClosed_singleton_of_wh (h m)).preimage g.continuous)
    (Set.disjoint_left.mpr fun _ (h₁ : _ = g m) (h₂ : _ = h m) ↦ hm (h₁.symm.trans h₂))
  refine ⟨g ⁻¹' (g '' Uᶜ)ᶜ ∩ h ⁻¹' (g '' Vᶜ)ᶜ, ?_, ?_, ?_⟩
  · rintro k ⟨hk₁, hk₂⟩ (hk : g k = h k)
    exact Set.disjoint_left.mp hUV (Classical.byContradiction fun hkU ↦ hk₁ ⟨k, hkU, rfl⟩)
      (Classical.byContradiction fun hkV ↦ hk₂ ⟨k, hkV, hk⟩)
  · exact ((isClosed_image_of_wh K g hUo.isClosed_compl).isOpen_compl.preimage g.continuous).inter
      ((isClosed_image_of_wh K g hVo.isClosed_compl).isOpen_compl.preimage h.continuous)
  · exact ⟨fun ⟨_, hn, e⟩ ↦ hn (hU e), fun ⟨_, hn, e⟩ ↦ hn (hV e)⟩

/-- A weak Hausdorff k-space has its diagonal closed in `k(X × X)`. -/
theorem isClosed_diag_of_wh (X : KTop.{u}) [WeakHausdorffSpace.{u} X] : IsClosed (diag X) :=
  (WithGeneratedByTopology.isClosed_iff (X := KTest.{u}) (Y := X × X)).2 fun K f ↦
    isClosed_eq_of_wh K (ContinuousMap.fst.comp f) (ContinuousMap.snd.comp f)

/-- A k-space whose diagonal is closed in `k(X × X)` is weak Hausdorff. -/
theorem wh_of_isClosed_diag (X : KTop.{u}) (hX : IsClosed (diag X)) :
    WeakHausdorffSpace.{u} X := by
  refine ⟨fun K g ↦ (IsGeneratedBy.isClosed_iff KTest.{u}).2 fun L f ↦ ?_⟩
  have hc : Continuous fun p : K × L ↦ ofP (A := X) (B := X) (g p.1) (f p.2) :=
    (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTest.{u})
      (fun p : K × L ↦ (g p.1, f p.2))).2
      ((g.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))
  have hS : IsClosed {p : K × L | g p.1 = f p.2} := hX.preimage hc
  have e : f ⁻¹' Set.range g = Prod.snd '' {p : K × L | g p.1 = f p.2} := by
    ext l
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(k, l), hk, rfl⟩
    · rintro ⟨⟨k, l'⟩, hk, rfl⟩
      exact ⟨k, hk⟩
  rw [e]
  exact (hS.isCompact.image continuous_snd).isClosed

/-- THE DIAGONAL CRITERION: a k-space is weak Hausdorff iff its diagonal is closed in the
k-product `k(X × X)`. -/
theorem wh_iff_isClosed_diag (X : KTop.{u}) : WeakHausdorffSpace.{u} X ↔ IsClosed (diag X) :=
  ⟨fun _ ↦ isClosed_diag_of_wh X, wh_of_isClosed_diag X⟩

end KTop
