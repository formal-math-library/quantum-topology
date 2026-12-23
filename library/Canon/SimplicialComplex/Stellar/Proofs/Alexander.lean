import Canon.Bridge.Proofs.Stellar.LinkedOrientation
import Canon.Lemmas.FurtherNotions.OrientedPL.Moves
import Canon.SimplicialComplex.Stellar.Proofs.CommonCycle

/-!
# Alexander's theorem for oriented singular 3-manifolds

Two oriented singular 3-manifolds with an orientation-preserving piecewise linear homeomorphism
between their realisations are joined by stellar moves that carry the orientation along.  Both are
joined to a common subdivision, on which the two orientations agree.

## Main results

* `FurtherNotions.OrientedPL.orientedPLHomeomorphic_iff`: the theorem, with its converse.
* `FurtherNotions.OrientedPL.isPLInvariant_iff`: piecewise linear invariants are the quantities that
  orientation-preserving piecewise linear homeomorphisms preserve.
-/

open Function Set Matrix Canon.Stellar PreAbstractSimplicialComplex Geometry.SimplicialComplex

noncomputable section

universe u

namespace FurtherNotions.OrientedPL

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex W}

/-- A piecewise linear homeomorphism of standard realisations in the coordinates of the vertices,
with its values. -/
theorem exists_plHomeomorph [Fintype {i // ({i} : Finset V) ∈ K.faces}]
    [Fintype {i // ({i} : Finset W) ∈ L.faces}] (e : PLEquiv K.realization L.realization) :
    ∃ g : Canon.PLHomeomorph K.vertexComplex L.vertexComplex,
      ∀ x (hx : x ∈ Canon.geometricRealization K.vertexComplex),
        g.toFun x = restrictCoords L (e.toEquiv ⟨extendCoords K x, extendCoords_mem_space hx⟩) := by
  have hto : ∀ x (hx : x ∈ Canon.geometricRealization K.vertexComplex),
      coordsMap K L e.toEquiv x = restrictCoords L (e.toEquiv ⟨_, extendCoords_mem_space hx⟩) :=
    fun x hx => dif_pos (extendCoords_mem_space hx)
  have hinv : ∀ x (hx : x ∈ Canon.geometricRealization L.vertexComplex),
      coordsMap L K e.toEquiv.symm x =
        restrictCoords K (e.toEquiv.symm ⟨_, extendCoords_mem_space hx⟩) :=
    fun x hx => dif_pos (extendCoords_mem_space hx)
  refine ⟨⟨coordsMap K L e.toEquiv, coordsMap L K e.toEquiv.symm, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, isPiecewiseAffineOn_coordsMap _ e.isPLMap_toFun,
    isPiecewiseAffineOn_coordsMap _ e.isPLMap_invFun⟩, hto⟩
  · rw [hto x hx]
    exact restrictCoords_mem (Subtype.coe_prop _)
  · rw [hinv x hx]
    exact restrictCoords_mem (Subtype.coe_prop _)
  · rw [hto x hx, hinv _ (restrictCoords_mem (Subtype.coe_prop _))]
    simp only [extendCoords_restrictCoords (Subtype.coe_prop _), Subtype.coe_eta,
      Equiv.symm_apply_apply]
    exact funext fun v => extendCoords_apply x v
  · rw [hinv x hx, hto _ (restrictCoords_mem (Subtype.coe_prop _))]
    simp only [extendCoords_restrictCoords (Subtype.coe_prop _), Subtype.coe_eta,
      Equiv.apply_symm_apply]
    exact funext fun v => extendCoords_apply x v

/-- A point of the realisation that vanishes at the vertices away from a simplex. -/
theorem apply_eq_zero_of_notMem_range {n : ℕ} {s : Fin n → {i // ({i} : Finset V) ∈ K.faces}}
    (ρ : Equiv.Perm (Fin n)) {x : V →₀ ℝ} (hx : x ∈ K.realization.space)
    (hs : ∀ v ∉ Finset.univ.image s, x v.1 = 0) :
    ∀ y ∉ Set.range (Subtype.val ∘ s ∘ ρ), x y = 0 := by
  intro y hy
  by_cases hyK : {y} ∈ K.faces
  · refine hs ⟨y, hyK⟩ fun h => hy ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact ⟨ρ.symm i, by simp [hi]⟩
  · exact apply_eq_zero_of_mem_space hx hyK

/-- Some reordering of a tetrahedron is positive, and its sign is the value of the chain. -/
theorem exists_perm_mem {P : Set (Fin 4 → V)} {z : (Fin 4 → V) →₀ ℤ}
    (hP : K.IsOrientation P) (hz : IsOrientationChain K P z) {u : Fin 4 → V} (hu : Injective u)
    (huK : Finset.univ.image u ∈ K.faces) :
    ∃ σ : Equiv.Perm (Fin 4), u ∘ σ ∈ P ∧ z u = (Equiv.Perm.sign σ : ℤ) := by
  classical
  have hzu := hz u
  rw [if_pos ⟨hu, huK⟩] at hzu
  by_cases h : u ∈ P
  · exact ⟨1, h, by simp [hzu, h]⟩
  · refine ⟨Equiv.swap 0 1, (hP.2.1 u hu huK _).2 (by simp [h]), by simp [hzu, h]⟩

/-- An orientation-preserving homeomorphism carries the chain of the one orientation to that of the
other. -/
theorem carriesChain [Fintype {i // ({i} : Finset V) ∈ K.faces}]
    [Fintype {i // ({i} : Finset W) ∈ L.faces}] {e : PLEquiv K.realization L.realization}
    {P : Set (Fin 4 → {i // ({i} : Finset V) ∈ K.faces})}
    {Q : Set (Fin 4 → {i // ({i} : Finset W) ∈ L.faces})}
    (he : IsOrientationPreserving e ((fun v => Subtype.val ∘ v) '' P)
      ((fun v => Subtype.val ∘ v) '' Q))
    {g : Canon.PLHomeomorph K.vertexComplex L.vertexComplex}
    (hg : ∀ x (hx : x ∈ Canon.geometricRealization K.vertexComplex),
      g.toFun x = restrictCoords L (e.toEquiv ⟨extendCoords K x, extendCoords_mem_space hx⟩))
    (hP : K.vertexComplex.toPreAbstractSimplicialComplex.IsOrientation P)
    (hQ : L.vertexComplex.toPreAbstractSimplicialComplex.IsOrientation Q)
    {z : (Fin 4 → {i // ({i} : Finset V) ∈ K.faces}) →₀ ℤ}
    {z' : (Fin 4 → {i // ({i} : Finset W) ∈ L.faces}) →₀ ℤ}
    (hz : IsOrientationChain K.vertexComplex.toPreAbstractSimplicialComplex P z)
    (hz' : IsOrientationChain L.vertexComplex.toPreAbstractSimplicialComplex Q z') :
    CarriesChain (d := 3) g z z' := by
  intro u t p hu ht huK htL hp hq haff hdK hdL
  obtain ⟨σ, hσ, hzσ⟩ := exists_perm_mem hP hz hu huK
  obtain ⟨τ, hτ, hzτ⟩ := exists_perm_mem hQ hz' ht htL
  have hpR : ∀ i, p i ∈ Canon.geometricRealization K.vertexComplex := fun i =>
    mem_iUnion₂.2 ⟨_, huK, hp i⟩
  have hge : ∀ i, g.toFun (p i) = _ := fun i => hg (p i) (hpR i)
  have hdet : ∀ (f : Fin 4 → Fin 4 → ℝ) (ρ : Equiv.Perm (Fin 4)),
      (Matrix.of fun i j => f i (ρ j)).det =
        ((Equiv.Perm.sign ρ : ℤ) : ℝ) * (Matrix.of fun i j => f i j).det := fun f ρ =>
    Matrix.det_permute' ρ (Matrix.of f)
  have key := he _ ⟨_, hσ, rfl⟩ _ ⟨_, hτ, rfl⟩
    (fun i => ⟨extendCoords K (p i), extendCoords_mem_space (hpR i)⟩)
    (fun i => apply_eq_zero_of_notMem_range σ (extendCoords_mem_space (hpR i)) fun v hv => by
      rw [extendCoords_apply]
      exact (hp i).2 v hv)
    (fun i => apply_eq_zero_of_notMem_range τ (Subtype.coe_prop _) fun v hv => by
      have := (hq i).2 v hv
      rwa [hge] at this)
    (fun c hc x hx => ?_)
  · rw [show (Matrix.of fun i j => extendCoords K (p i) ((Subtype.val ∘ u ∘ σ) j)) =
        Matrix.of fun i j => p i (u (σ j)) from Matrix.ext fun i j => extendCoords_apply _ _,
      show (Matrix.of fun i j => (e.toEquiv ⟨extendCoords K (p i), extendCoords_mem_space (hpR i)⟩ :
          W →₀ ℝ) ((Subtype.val ∘ t ∘ τ) j)) = Matrix.of fun i j => g.toFun (p i) (t (τ j)) from
        Matrix.ext fun i j => (congrFun (hge i) _).symm, hdet fun i j => p i (u j),
      hdet fun i j => g.toFun (p i) (t j)] at key
    rw [hzσ, hzτ]
    generalize (Matrix.of fun i j => p i (u j)).det = a at key hdK ⊢
    generalize (Matrix.of fun i j => g.toFun (p i) (t j)).det = b at key hdL ⊢
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;>
      rcases lt_or_gt_of_ne hdK with h₁ | h₁ <;> rcases lt_or_gt_of_ne hdL with h₂ | h₂ <;>
      simp [hs, ht, h₁, h₂] at key ⊢ <;> nlinarith
  · have hx' : restrictCoords K x = ∑ i, c i • p i := by
      rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact congrArg _ (funext fun v => extendCoords_apply _ v)
    have hxR := restrictCoords_mem x.2
    have h := hg _ hxR
    simp only [extendCoords_restrictCoords x.2, Subtype.coe_eta] at h
    rw [hx', haff c hc.1 hc.2] at h
    rw [← extendCoords_restrictCoords (K := L) (e.toEquiv x).2, ← h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hge, extendCoords_restrictCoords (Subtype.coe_prop _)]

/-- A choice of a vertex in each carrier. -/
def carrierVertex {V : Type*} (x : Label V) : V := x.1.2.choose

omit [DecidableEq V] in
/-- The chosen vertex lies in the carrier. -/
theorem carrierVertex_mem (x : Label V) : carrierVertex x ∈ carrier x := x.1.2.choose_spec

/-- The chain of an orientation of a singular manifold is a cycle. -/
theorem isCycle_of_isOrientationChain (hK : K.IsSingularManifold)
    {P : Set (Fin 4 → V)} (hP : K.IsOrientation P) {c : (Fin 4 → V) →₀ ℤ}
    (hc : IsOrientationChain K P c) : IsCycle (insert ∅ K.faces) c := by
  obtain ⟨c', hc', h⟩ := exists_isOrientationChain hK hP
  exact hc.unique hc' ▸ h

/-- The chain of an orientation has values `±1` on the orderings of the tetrahedra. -/
theorem mul_self_eq_one {P : Set (Fin 4 → V)} {c : (Fin 4 → V) →₀ ℤ}
    (hc : IsOrientationChain K P c) {u : Fin 4 → V} (hu : Injective u)
    (huK : Finset.univ.image u ∈ K.faces) : c u * c u = 1 := by
  rw [hc u, if_pos ⟨hu, huK⟩]
  split_ifs <;> norm_num

/-- The faces of a singular manifold have at most four vertices. -/
theorem card_le_of_mem_baseFaces {M : AbstractSimplicialComplex V}
    (hM : M.toPreAbstractSimplicialComplex.IsSingularManifold) :
    ∀ s ∈ baseFaces M, s.card ≤ 3 + 1 := by
  rintro s (rfl | hs)
  exacts [by simp, hM.2.1 s hs]

/-- A complex linked to an oriented singular manifold has an orientation over that of the manifold,
and stellar moves join the two. -/
theorem hasOrientedProperty_of_linked [Fintype V] {M : AbstractSimplicialComplex V}
    {P : Set (Fin 4 → V)} (hM : M.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hP : M.toPreAbstractSimplicialComplex.IsOrientation P) {z : (Fin 4 → V) →₀ ℤ}
    (hz : IsOrientationChain M.toPreAbstractSimplicialComplex P z) {A : Set (Finset (Label V))}
    (hA : Linked carrier (baseFaces M) (labelledFaces M) A) :
    HasOrientedProperty carrierVertex z
      (IsPLInvariant.OrientedPLHomeomorphic M.toPreAbstractSimplicialComplex P) A := by
  have hinj : InjOn (baseLabel (V := V)) M.toPreAbstractSimplicialComplex.vertices :=
    baseLabel_injective.injOn
  refine (hasOrientedProperty_iff_of_linked ?_ carrierVertex_mem (fun x y h => ?_)
    (fun N Q u v w hN hQ huv _ hw _ _ => ?_) (fun N Q r hN hQ hr _ _ => ?_) hA).1 ?_
  · rintro s (rfl | hs)
    exacts [by simp, hM.2.1 s hs]
  · exact congrArg (fun s : {s : Finset V // s.Nonempty} => s.2.choose) (Subtype.ext h)
  · have h := orientedPLHomeomorphic_stellarSubdivision hN hQ huv hw
    exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  · have h := orientedPLHomeomorphic_map hQ hN.finite_vertices.countable hr
    exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  · refine ⟨_, _, generated_labelledFaces M ▸ hM.map_of_injOn hinj,
      generated_labelledFaces M ▸ hP.map_of_injOn hinj,
      generated_labelledFaces M ▸ hz.map hinj hP, ?_,
      generated_labelledFaces M ▸ orientedPLHomeomorphic_map hP hM.finite_vertices.countable hinj⟩
    rw [push_push, show carrierVertex ∘ baseLabel = id from funext fun v =>
      Finset.mem_singleton.1 (carrierVertex_mem (baseLabel v)), push_id]

/-- **Alexander's theorem with orientations.**  Oriented singular 3-manifolds with an
orientation-preserving piecewise linear homeomorphism between their realisations are joined by
stellar moves that carry the orientation along. -/
theorem orientedPLHomeomorphic_of_isOrientationPreserving {P : Set (Fin 4 → V)}
    {Q : Set (Fin 4 → W)} (hK : K.IsSingularManifold) (hL : L.IsSingularManifold)
    (hP : K.IsOrientation P) (hQ : L.IsOrientation Q) {e : PLEquiv K.realization L.realization}
    (he : IsOrientationPreserving e P Q) : IsPLInvariant.OrientedPLHomeomorphic K P L Q := by
  classical
  have := finite_subtype_singleton_mem hK.1
  have := finite_subtype_singleton_mem hL.1
  have := Fintype.ofFinite {i // ({i} : Finset V) ∈ K.faces}
  have := Fintype.ofFinite {i // ({i} : Finset W) ∈ L.faces}
  -- both complexes on the types of their vertices
  have hKv := map_val_vertexComplex K
  have hLv := map_val_vertexComplex L
  have hK' : K.vertexComplex.toPreAbstractSimplicialComplex.IsSingularManifold :=
    IsSingularManifold.of_map Subtype.val_injective.injOn (hKv.symm ▸ hK)
  have hL' : L.vertexComplex.toPreAbstractSimplicialComplex.IsSingularManifold :=
    IsSingularManifold.of_map Subtype.val_injective.injOn (hLv.symm ▸ hL)
  obtain ⟨P, hP', rfl⟩ := IsOrientation.exists_image_eq (K := K.vertexComplex.1)
    (f := Subtype.val) Subtype.val_injective.injOn (hKv.symm ▸ hP)
  obtain ⟨Q, hQ', rfl⟩ := IsOrientation.exists_image_eq (K := L.vertexComplex.1)
    (f := Subtype.val) Subtype.val_injective.injOn (hLv.symm ▸ hQ)
  obtain ⟨z, hz, -⟩ := exists_isOrientationChain hK' hP'
  obtain ⟨z', hz', hz'L⟩ := exists_isOrientationChain hL' hQ'
  -- the common subdivision, with an orientation over either side
  obtain ⟨g, hg⟩ := exists_plHomeomorph e
  obtain ⟨A, r, p, hA, hr, hB, hp, hlin, -⟩ := exists_common_subdivision g
  obtain ⟨R, c, hAm, hR, hc, hcz, hKA⟩ := hasOrientedProperty_of_linked hK' hP' hz hA
  obtain ⟨S, c', hBm, hS, hc', hcz', hLB⟩ := hasOrientedProperty_of_linked hL' hQ' hz' hB
  have hAc : IsComplex A :=
    (isComplex_iff_of_linked hA).1 (isComplex_image (isComplex_baseFaces _) _)
  have hrA : InjOn r (generated A).vertices := hr.mono vertices_generated_subset
  have hgen := generated_image hAc r
  have hcA := isCycle_of_isOrientationChain hAm hR hc
  rw [insert_faces_generated hAc] at hcA
  have hRr : IsOrientationChain (generated (Finset.image r '' A)) ((fun v => r ∘ v) '' R)
      (push r c) := hgen ▸ hc.map hrA hR
  have hRo : (generated (Finset.image r '' A)).IsOrientation ((fun v => r ∘ v) '' R) :=
    hgen ▸ hR.map_of_injOn hrA
  -- the two orientations of the common subdivision agree
  have hpush : push carrierVertex (push r c) = z' :=
    push_eq_of_carriesChain (carriesChain he hg hP' hQ' hz hz') (card_le_of_mem_baseFaces hK')
      (card_le_of_mem_baseFaces hL') (fun _ => mul_self_eq_one hz)
      (fun _ => mul_self_eq_one hz') hz'L hA.carried_of_base
      (fun s hs => by
        simpa [Finset.image_biUnion, Function.comp_def] using
          hB.carried_of_base _ (mem_image_of_mem _ hs)) hp hlin hcA carrierVertex_mem hcz
      carrierVertex_mem
  have hcc' : push r c = c' := by
    have h₁ := isCycle_of_isOrientationChain hBm hRo hRr
    have h₂ := isCycle_of_isOrientationChain hBm hS hc'
    rw [insert_faces_generated (isComplex_image hAc r)] at h₁ h₂
    exact (hB.bijOn_push (card_le_of_mem_baseFaces hL') carrierVertex_mem).injOn h₁ h₂
      (hpush.trans hcz'.symm)
  obtain rfl := hRr.eq_orientation (hcc'.symm ▸ hc') hRo hS
  -- the chain of moves
  have hAB := orientedPLHomeomorphic_map hR hAm.finite_vertices.countable hrA
  rw [← hgen] at hAB
  have hKK := orientedPLHomeomorphic_map hP' hK'.finite_vertices.countable
    (f := Subtype.val) Subtype.val_injective.injOn
  have hLL := orientedPLHomeomorphic_map hQ' hL'.finite_vertices.countable
    (f := Subtype.val) Subtype.val_injective.injOn
  rw [hKv] at hKK
  rw [hLv] at hLL
  exact hKK.symm.trans (hKA.trans (hAB.trans (hLB.symm.trans hLL)))

/-- **Alexander's theorem with orientations, both ways.**  Two oriented singular 3-manifolds are
joined by stellar moves that carry the orientation along exactly when there is an
orientation-preserving piecewise linear homeomorphism between their realisations. -/
theorem orientedPLHomeomorphic_iff {P : Set (Fin 4 → V)} {Q : Set (Fin 4 → W)}
    (hK : K.IsSingularManifold) (hL : L.IsSingularManifold) (hP : K.IsOrientation P)
    (hQ : L.IsOrientation Q) :
    IsPLInvariant.OrientedPLHomeomorphic K P L Q ↔
      ∃ e : PLEquiv K.realization L.realization, IsOrientationPreserving e P Q :=
  ⟨exists_isOrientationPreserving hK, fun ⟨_, he⟩ =>
    orientedPLHomeomorphic_of_isOrientationPreserving hK hL hP hQ he⟩

/-- A quantity is a piecewise linear invariant of oriented singular 3-manifolds exactly when it is
the same for any two with an orientation-preserving piecewise linear homeomorphism between their
realisations. -/
theorem isPLInvariant_iff {α : Type*}
    {F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α} :
    IsPLInvariant F ↔ ∀ (V W : Type u) [LinearOrder V] [LinearOrder W]
      (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
      (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)),
      K.IsSingularManifold → L.IsSingularManifold → K.IsOrientation P → L.IsOrientation Q →
        ∀ e : PLEquiv K.realization L.realization, IsOrientationPreserving e P Q →
          F V K P = F W L Q :=
  ⟨fun h _ _ _ _ _ _ _ _ hK hL hP hQ _ he =>
    h _ _ _ _ _ _ hK hL (orientedPLHomeomorphic_of_isOrientationPreserving hK hL hP hQ he),
    fun h _ _ _ _ _ _ _ _ hK hL hPL =>
      let ⟨e, he⟩ := exists_isOrientationPreserving hK hPL
      h _ _ _ _ _ _ hK hL hPL.1 hPL.2.1 e he⟩

end FurtherNotions.OrientedPL

end
