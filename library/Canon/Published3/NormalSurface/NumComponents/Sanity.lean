import Canon.Lemmas.NormalSurface.Gluing.Isotopy
import Canon.Lemmas.NormalSurfaces.LinkSurface
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Published3.NormalSurface.NumComponents
import Canon.Published3.NormalSurface.VertexLinkCoordinates.Sanity

/-!
# Tests for the number of components of a normal surface

* It is the number of components of every surface with the given coordinates.
* The empty surface has no component, and the link of a vertex has one.
-/

namespace Published3.NormalSurface.NumComponentsSanity

open NormalSurfaces TetrahedralGluing

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ}

/-- **The coordinates determine the number of components**: it is that of every surface with these
coordinates. -/
theorem numComponents_eq (h : g.HasPieceCoordinates S x) :
    numComponents g x = Nat.card (ConnectedComponents S) := by
  have key : {n | ∃ S : Set g.space, g.HasPieceCoordinates S x ∧
      Nat.card (ConnectedComponents S) = n} = {Nat.card (ConnectedComponents S)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨S, h, rfl⟩, ?_⟩
    rintro _ ⟨S', h', rfl⟩
    obtain ⟨H, -, -, rfl, -⟩ := h'.isNormallyIsotopic h
    let e := (H 1).image S'
    exact Nat.card_congr (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
      rw [show e ⁻¹' {y} = {e.symm y} from e.toEquiv.preimage_eq_iff_eq_image _ _ |>.2 (by simp)]
      exact isConnected_singleton).toEquiv
  rw [numComponents, key, csInf_singleton]

/-- The empty surface has no component. -/
theorem numComponents_zero : ∀ {τ : Type} (g : TetrahedralGluing τ), numComponents g 0 = 0 := by
  intro τ g
  have h : g.HasPieceCoordinates ∅ 0 := fun t => by
    have : IsEmpty (Σ k : Fin 10, Fin ((0 : τ × Fin 10 → ℕ) (t, k))) := ⟨fun p => p.2.elim0⟩
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, (Set.iUnion_of_empty _).symm⟩
  rw [numComponents_eq h]
  have : IsEmpty (ConnectedComponents (∅ : Set g.space)) :=
    ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun y _ => y.2⟩
  exact Nat.card_of_isEmpty

/-- The link of a vertex is connected. -/
theorem isConnected_linkSet [Finite τ] (g : TetrahedralGluing τ) (t : τ) (a : Fin 4) :
    IsConnected (linkSet g (g.vertex t a)) :=
  isConnected_of_hasPieceCoordinates (isVertexLink_linkSet g t a).hasPieceCoordinates
    (isConnectedCoordinates_linkCoordinates g t a) fun s =>
      (Finset.sum_eq_zero fun o _ => dif_neg (by simp; omega)).trans_le zero_le_one

/-- The link of a vertex has one component. -/
theorem numComponents_vertexLinkCoordinates [Finite τ] (t : τ) (a : Fin 4) :
    numComponents g (vertexLinkCoordinates g (g.vertex t a)) = 1 := by
  have := isConnected_iff_connectedSpace.1 (isConnected_linkSet g t a)
  rw [numComponents_eq (isVertexLink_iff_hasPieceCoordinates.1 (isVertexLink_linkSet g t a)).2,
    Nat.card_unique]

/-- The link of a vertex is closed. -/
theorem isClosed_linkSet (g : TetrahedralGluing τ) (v : g.space) : IsClosed (linkSet g v) := by
  refine isClosed_coinduced.2 (isClosed_sigma_iff.2 fun t => ?_)
  have h : g.tetrahedronPart t (linkSet g v) =
      ⋃ a ∈ {a | g.vertex t a = v}, {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = 3 / 4} := by
    ext x
    simp [mem_tetrahedronPart_linkSet, NormalSurfaces.cornerTriangle]
  refine (show IsClosed (g.tetrahedronPart t (linkSet g v)) from h ▸ ?_)
  exact (Set.toFinite _).isClosed_biUnion fun a _ =>
    isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const

/-- **The links of all vertices**, with one triangle at every corner of every tetrahedron, have as
many components as there are vertices. -/
theorem numComponents_links [Finite τ] : numComponents g (fun p => if p.2.val < 4 then 1 else 0) =
    Nat.card (Set.range fun c : τ × Fin 4 => g.vertex c.1 c.2) := by
  let V := Set.range fun c : τ × Fin 4 => g.vertex c.1 c.2
  let S : Set g.space := ⋃ v : V, linkSet g v
  have hlt : ∀ p : Σ k : Fin 10, Fin (if k.val < 4 then 1 else 0), p.1.val < 4 := fun p =>
    by_contra fun h => p.2.pos.ne' (if_neg h)
  have hS : g.HasPieceCoordinates S (fun p => if p.2.val < 4 then 1 else 0) := fun t => by
    refine ⟨fun p => NormalSurfaces.cornerTriangle ⟨p.1.val, hlt p⟩, fun p => ?_, fun p q hpq => ?_,
      ?_⟩
    · exact (isPieceOfType_corner ⟨p.1.val, hlt p⟩).symm ▸ isDiscSeparating_cornerTriangle _
    · refine disjoint_cornerTriangle fun h => hpq ?_
      obtain ⟨k, i⟩ := p
      obtain ⟨l, j⟩ := q
      obtain rfl : k = l := Fin.ext (Fin.mk.inj h)
      have : Subsingleton (Fin (if k.val < 4 then 1 else 0)) := by
        rw [if_pos (hlt ⟨k, i⟩)]
        infer_instance
      exact congrArg _ (Subsingleton.elim i j)
    · ext x
      rw [Set.mem_iUnion]
      refine (Set.mem_iUnion (s := fun v : V => linkSet g v)).trans ⟨?_, ?_⟩
      · rintro ⟨v, a, -, ha⟩
        exact ⟨⟨a.castLE (by decide), ⟨0, by simp⟩⟩, ha⟩
      · rintro ⟨p, hp⟩
        exact ⟨⟨_, (t, ⟨p.1.val, hlt p⟩), rfl⟩, _, rfl, hp⟩
  let U : V → Set S := fun v => Subtype.val ⁻¹' linkSet g v
  have hdisj : Pairwise (Function.onFun Disjoint U) := fun v w hvw =>
    Set.disjoint_left.2 fun ⟨y, _⟩ hv hw => hvw (Subtype.ext (by
      obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep y
      obtain ⟨a, ha, hxa⟩ := hv
      obtain ⟨b, hb, hxb⟩ := hw
      rw [← ha, ← hb, show a = b from
        by_contra fun h => Set.disjoint_left.1 (disjoint_cornerTriangle h) hxa hxb]))
  have hU : ⋃ v, U v = Set.univ :=
    (Set.preimage_iUnion (s := fun v : V => linkSet g v)).symm.trans (Subtype.coe_preimage_self S)
  have hcl : ∀ v, IsClosed (U v) := fun v => (isClosed_linkSet g v).preimage continuous_subtype_val
  have hclopen : ∀ v, IsClopen (U v) := fun v => by
    refine ⟨hcl v, isClosed_compl_iff.1 ?_⟩
    have h : (U v)ᶜ = ⋃ w ∈ {w | w ≠ v}, U w := by
      ext y
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 (hU.symm ▸ Set.mem_univ y : y ∈ ⋃ v, U v)
      rw [Set.mem_iUnion₂]
      exact ⟨fun h => ⟨w, fun e => h (e ▸ hw), hw⟩,
        fun ⟨w', hne, hw'⟩ hv => Set.disjoint_left.1 (hdisj hne) hw' hv⟩
    exact h ▸ (Set.toFinite _).isClosed_biUnion fun w _ => hcl w
  rw [numComponents_eq hS]
  refine Nat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hU ?_)
  rintro ⟨_, ⟨t, a⟩, rfl⟩
  have := isConnected_iff_connectedSpace.1 (isConnected_linkSet g t a)
  have h := isConnected_range (continuous_inclusion
    (Set.subset_iUnion (fun v : V => linkSet g v) ⟨_, (t, a), rfl⟩))
  rwa [Set.range_inclusion] at h

end Published3.NormalSurface.NumComponentsSanity
