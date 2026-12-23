/-
Tests for the map of twisted cellular chains given by a map of coverings.
-/
import Canon.Lemmas.CWComplex.CircleTorsion
import Canon.Lemmas.CWComplex.CoveringCoefficients
import Canon.Published2.CoveringChainMap

/-!
# Tests for maps of coverings on twisted chains

* The identity is a cellular map of coverings, and so is every covering transformation of an abelian
  covering; a constant map is none along the identity of a group with two elements or more.
* The chain of a cell goes to the chain of the image of the cell.
* The identity induces the identity, and a covering transformation multiplies by its value.
* The doubling of the line over the circle multiplies the edge by `1 + t`.
-/

namespace Published2.CoveringChainMap.Sanity

universe u v w w'

open AlgebraicTopology Metric Topology Topology.CWComplex Topology.RelCWComplex Set

variable {E X E' X' : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [TopologicalSpace E'] [TopologicalSpace X'] [T2Space X']
  [CWComplex (univ : Set X')] {p : E → X} {p' : E' → X'} {G : Type w} {G' : Type w'} [Group G]
  [Group G'] [MulAction G E] [MulAction G' E'] {θ : G →* G'} {f : C(E, E')} {F : Type v} [Field F]

/-- Example. The identity of a covering is a cellular map of coverings. -/
theorem isCellularLift_id : IsCellularLift p p (MonoidHom.id G) (ContinuousMap.id E) :=
  ⟨fun _ _ => rfl, fun _ => mapsTo_id _⟩

/-- Property. Along the identity of a group with more than one element no constant map is a cellular
map of coverings. -/
theorem not_isCellularLift_const [Nontrivial G] (hp : IsQuotientCoveringMap p G) (e : E) :
    ¬ IsCellularLift p p (MonoidHom.id G) (ContinuousMap.const E e) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨U, hU, hU'⟩ := hp.disjoint e
  have he := mem_of_mem_nhds hU
  exact hg (hU' g ⟨e, ⟨e, he, (h.map_smul g e).symm⟩, he⟩)

/-- Property. The chain `1 ⊗ c` goes to `1 ⊗ f_*(c)`. -/
theorem map_mk (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G')
    (hf : IsCellularLift p p' θ f) (φ : MonoidAlgebra ℤ G' →+* F) (n : ℕ)
    (c : (coveringCellularChainComplex hp).X n) :
    ((map hp hp' hf φ).f n).hom (ExtendScalars.mk _ c) =
      ExtendScalars.mk φ (Links.cellularMap hp hp' hf.mapsTo n c) :=
  ExtendScalars.semilinearMap_mk _ φ _ (Links.cellularMap_smul hp hp' hf.mapsTo hf.map_smul n) c

/-- Example. A covering transformation of a covering with abelian group is a cellular map of
coverings along the identity. -/
theorem isCellularLift_smulMap {G : Type w} [CommGroup G] [MulAction G E] [ContinuousConstSMul G E]
    (hp : IsQuotientCoveringMap p G) (g : G) :
    IsCellularLift p p (MonoidHom.id G) (smulMap G g : C(E, E)) :=
  ⟨fun h e => smul_comm g h e,
    mapsTo_smul_liftedSkeletonLT _ G (fun g _ => hp.map_smul g) g⟩

/-- Property. On twisted chains a covering transformation `g` of a covering with abelian group is
the multiplication by `φ(g)`. -/
theorem map_smulMap {G : Type w} [CommGroup G] [MulAction G E] [ContinuousConstSMul G E]
    (hp : IsQuotientCoveringMap p G) (g : G) (φ : MonoidAlgebra ℤ G →+* F) (n : ℕ)
    (c : (coveringCellularChainComplex hp).X n) :
    ((map hp hp (isCellularLift_smulMap hp g) φ).f n).hom (ExtendScalars.mk _ c) =
      φ (MonoidAlgebra.of ℤ G g) • ExtendScalars.mk φ c := by
  rw [map_mk, ← ExtendScalars.mk_smul, Links.of_smul_coveringChain]
  rfl

/-- Property. The identity of a covering induces the identity of the twisted chains. -/
theorem map_id (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) (n : ℕ)
    (c : (coveringCellularChainComplex hp).X n) :
    ((map hp hp isCellularLift_id φ).f n).hom (ExtendScalars.mk _ c) = ExtendScalars.mk φ c := by
  refine (map_mk _ _ _ _ _ _).trans (congrArg (ExtendScalars.mk φ) ?_)
  exact congrArg (fun ψ => ψ.hom c) (relativeHomology.map_id ℤ _ _ _ n)

/-- Property. The chain of a cell goes to the chain of its image. -/
theorem map_cellClass (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G')
    (hf : IsCellularLift p p' θ f) (φ : MonoidAlgebra ℤ G' →+* F) (n : ℕ)
    (b : C(closedBall (0 : Fin n → ℝ) 1, E))
    (hb : ∀ x, b x ∈ liftedSkeletonLT p (univ : Set X) (n + 1))
    (hs : ∀ x : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
      b x ∈ liftedSkeletonLT p (univ : Set X) n) :
    haveI := hp.toContinuousConstSMul
    haveI := hp'.toContinuousConstSMul
    ((map hp hp' hf φ).f n).hom (ExtendScalars.mk _
        (equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n b)) =
      ExtendScalars.mk φ
        (equivariantCellClass ℤ (univ : Set X') G' (fun g _ => hp'.map_smul g) n (f.comp b)) := by
  refine (map_mk _ _ _ _ _ _).trans (congrArg (ExtendScalars.mk φ) ?_)
  exact relativeHomology.map_ofSimplex ℤ _ n f _ _ _ (b.comp (stdSimplex.toClosedBall n))
    (fun _ => hb _) (isCycle_toRelativeChainComplex_ofSimplex_of_boundary ℤ
      (liftedSkeletonLT_subset_succ p _ n) n (b.comp (stdSimplex.toClosedBall n)) (fun _ => hb _)
      fun z hz => hs _ ((stdSimplex.norm_toClosedBall_eq_one_iff n z).2 hz))

/-! ### The line over the circle -/

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.continuousConstSMul_deck

/-- The translations of the line by integers. -/
private abbrev Deck : Type := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))

/-- Example. The doubling `x ↦ 2x` of the line is a cellular map of coverings of the circle, along
the homomorphism that doubles the translations. -/
theorem isCellularLift_double :
    IsCellularLift ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
      (powMonoidHom 2 : Deck →* Deck) ⟨fun x => 2 * x, by fun_prop⟩ := by
  refine ⟨fun g x => ?_, fun n => ?_⟩
  · obtain ⟨k, rfl⟩ := deck_surjective g
    have h : (powMonoidHom 2 : Deck →* Deck) (deck k) = deck (k + k) := by
      rw [deck_add, powMonoidHom_apply, sq]
    change 2 * (deck k • x) = (powMonoidHom 2 : Deck →* Deck) (deck k) • (2 * x)
    rw [h, deck_smul, deck_smul]
    push_cast
    ring
  · match n with
    | 0 =>
      rw [liftedSkeletonLT_zero]
      exact mapsTo_empty _ _
    | 1 =>
      intro x hx
      obtain ⟨k, rfl⟩ := (mem_liftedSkeletonLT_one_iff x).1 hx
      exact (mem_liftedSkeletonLT_one_iff _).2 ⟨2 * k, by push_cast; rfl⟩
    | n + 2 =>
      rw [liftedSkeletonLT_add_two]
      exact mapsTo_univ _ _

private theorem eq_smul_of_comm {F A B A' B' : Type*} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup A'] [Module F A'] [AddCommGroup B'] [Module F B']
    {d : A →ₗ[F] B} {d' : A' →ₗ[F] B'} {f₁ : A' →ₗ[F] A} {f₀ : B' →ₗ[F] B}
    (h : d ∘ₗ f₁ = f₀ ∘ₗ d') {e : A} {e' : A'} {v : B} {v' : B'} {t t' : F}
    (he : ∃ r : F, f₁ e' = r • e) (hd : d e = ((t - 1) * t ^ (0 - 0 : ℤ)) • v)
    (hd' : d' e' = ((t' - 1) * t' ^ (0 - 0 : ℤ)) • v') (hv : f₀ v' = v) (hv0 : v ≠ 0)
    (ht' : t' = t * t) (ht : t ≠ 1) : f₁ e' = (1 + t) • e := by
  obtain ⟨r, hr⟩ := he
  have h' := LinearMap.congr_fun h e'
  simp only [LinearMap.comp_apply, hr, map_smul, hd, hd', hv, sub_self, zpow_zero, mul_one,
    smul_smul] at h'
  have h₀ : r * (t - 1) = (1 + t) * (t - 1) :=
    (smul_left_injective F hv0 h').trans (by rw [ht']; ring)
  rw [hr, mul_right_cancel₀ (sub_ne_zero.2 ht) h₀]

/-- Value. Doubling sends the edge `[0, 1]` to the path along `[0, 1]` and `[1, 2]`: in the twisted
chains the edge is multiplied by `1 + t`, where `t ≠ 1` is the value of the translation by `1`. -/
theorem map_double {F : Type u} [Field F] (φ : MonoidAlgebra ℤ Deck →+* F)
    (ht : φ (MonoidAlgebra.of ℤ Deck (deck 1)) ≠ 1) :
    ((map isQuotientCoveringMap_coe isQuotientCoveringMap_coe isCellularLift_double φ).f 1).hom
        (ExtendScalars.mk _ (equivariantCellClass ℤ (univ : Set UnitAddCircle) Deck coe_smul 1
          (edgeLift 0))) =
      (1 + φ (MonoidAlgebra.of ℤ Deck (deck 1))) • ExtendScalars.mk φ
        (equivariantCellClass ℤ (univ : Set UnitAddCircle) Deck coe_smul 1 (edgeLift 0)) := by
  set θ : Deck →* Deck := powMonoidHom 2
  set φ' := φ.comp (MonoidAlgebra.mapDomainRingHom ℤ θ)
  set t := φ (MonoidAlgebra.of ℤ Deck (deck 1))
  have ht' : φ' (MonoidAlgebra.of ℤ Deck (deck 1)) = t * t := by
    have h : MonoidAlgebra.mapDomainRingHom ℤ θ (MonoidAlgebra.of ℤ Deck (deck 1)) =
        MonoidAlgebra.of ℤ Deck (deck 1) * MonoidAlgebra.of ℤ Deck (deck 1) := by
      rw [← map_mul, ← sq]
      exact MonoidAlgebra.mapDomain_single
    rw [← map_mul, ← h]
    rfl
  -- the value on the vertex
  have hv : ((map isQuotientCoveringMap_coe isQuotientCoveringMap_coe isCellularLift_double φ).f
      0).hom (ExtendScalars.mk _ (equivariantCellClass ℤ (univ : Set UnitAddCircle) Deck coe_smul 0
        (vertexLift 0))) = ExtendScalars.mk φ
          (equivariantCellClass ℤ (univ : Set UnitAddCircle) Deck coe_smul 0 (vertexLift 0)) := by
    refine (map_cellClass isQuotientCoveringMap_coe isQuotientCoveringMap_coe
      isCellularLift_double φ 0 (vertexLift 0)
      (fun x => (mem_liftedSkeletonLT_one_iff _).2 ⟨0, rfl⟩) fun x hx => ?_).trans ?_
    · rw [Subsingleton.elim (x : Fin 0 → ℝ) 0, norm_zero] at hx
      exact absurd hx zero_ne_one
    · congr 2
      ext x
      simp [vertexLift_apply]
  obtain ⟨c, hc⟩ := exists_basis_extendScalars φ 0 0 (fun _ _ => 1) cellOrder
  have h₁ := map_mk_equivariantCellClass_edgeLift φ 0 0
  have h₂ := map_mk_equivariantCellClass_edgeLift φ' 0 0
  have h₃ := (map isQuotientCoveringMap_coe isQuotientCoveringMap_coe
    isCellularLift_double φ).comm 1 0
  refine eq_smul_of_comm (congrArg ModuleCat.Hom.hom h₃) ?_ h₁ h₂ hv
    (mk_equivariantCellClass_vertexLift_ne_zero φ 0) ht' ht
  -- the chains of degree one are the multiples of the edge
  have h₄ : ∀ x, ∃ r : F, x = r • c 1 (0 : Fin 1) := fun x =>
    ⟨(c 1).repr x (0 : Fin 1), ((c 1).sum_repr x).symm.trans (Fin.sum_univ_one _)⟩
  obtain ⟨r, hr⟩ := h₄ (((map isQuotientCoveringMap_coe isQuotientCoveringMap_coe
    isCellularLift_double φ).f 1).hom (ExtendScalars.mk _
      (equivariantCellClass ℤ (univ : Set UnitAddCircle) Deck coe_smul 1 (edgeLift 0))))
  exact ⟨r, hr.trans (congrArg (r • ·) ((hc 1 (0 : Fin 1)).trans
    (congrArg (ExtendScalars.mk φ) (one_smul ℤˣ _))))⟩

end Circle

end Published2.CoveringChainMap.Sanity
