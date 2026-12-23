import Canon.Hyperbolic.CuspCompactification

/-!
# Maps between hyperbolic manifolds with their cusp points

Let `Γ` be a group of isometries of hyperbolic 3-space. Hyperbolic space with the parabolic fixed
points of `Γ` adjoined is acted on by the Möbius transformations in `Γ`, and its orbit space is the
cusp compactification of the manifold `H³/Γ`. More generally a Möbius transformation `g` carries it
to the space that belongs to the conjugate group `g Γ g⁻¹`.

## Main definitions

* `Published3.cuspidalMap g h`: the continuous map that a Möbius transformation `g` induces on
  hyperbolic space with parabolic fixed points.
* `Published3.toCuspCompactification S`: the canonical map of a complete hyperbolic 3-manifold to
  its cusp compactification.
-/

open scoped MatrixGroups OnePoint

noncomputable section

namespace Published3

open Hyperbolic

variable {Γ Γ' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The Möbius transformations at infinity form an action of `SL(2, ℂ)`. -/
private theorem moebiusAtInfinity_comp (g k : SL(2, ℂ)) (p : OnePoint ℂ) :
    moebiusAtInfinity g (moebiusAtInfinity k p) = moebiusAtInfinity (g * k) p := by
  simp [moebiusAtInfinity, mul_smul]

/-- Open horoballs are open. -/
private theorem isOpen_horoball (k : SL(2, ℂ)) : IsOpen (horoball k) :=
  (IsometryEquiv.constSMul k).toHomeomorph.isOpenMap {p : UpperHalfSpace | 1 < p.t}
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))

/-- A point lies in the translate by `g⁻¹` of a horoball exactly when its image under `g` lies in
the horoball. -/
private theorem mem_horoball_inv_mul (g k : SL(2, ℂ)) (x : UpperHalfSpace) :
    x ∈ horoball (g⁻¹ * k) ↔ g • x ∈ horoball k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp [mul_smul]⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, by simp only [mul_smul]; rw [inv_smul_eq_iff]; exact e⟩

/-- A Möbius transformation `g` with `g Γ g⁻¹ ⊆ Γ'` carries the parabolic fixed points of `Γ` to
parabolic fixed points of `Γ'`. -/
theorem isParabolicFixedPoint_moebiusAtInfinity {g : SL(2, ℂ)}
    (h : ∀ γ ∈ Γ, moebius g * γ * (moebius g)⁻¹ ∈ Γ') {p : OnePoint ℂ}
    (hp : IsParabolicFixedPoint Γ p) : IsParabolicFixedPoint Γ' (moebiusAtInfinity g p) := by
  obtain ⟨k, hk, hpar, hfix⟩ := hp
  refine ⟨g * k * g⁻¹, by simpa using h _ hk, ?_, ?_⟩
  · have := (Matrix.isParabolic_conj_iff (Matrix.SpecialLinearGroup.toGL g)).2 hpar
    rwa [← Matrix.coe_units_inv, ← map_inv] at this
  · rw [moebiusAtInfinity_comp, inv_mul_cancel_right, ← moebiusAtInfinity_comp, hfix]

/-- A map between spaces with parabolic fixed points that is the isometry `g` on hyperbolic space
and its Möbius transformation on the parabolic fixed points is continuous. -/
private theorem continuous_of_moebius {g : SL(2, ℂ)}
    {f : CuspidalHalfSpace Γ → CuspidalHalfSpace Γ'}
    (h : ∀ p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p},
      IsParabolicFixedPoint Γ' (moebiusAtInfinity g p.1))
    (hf : ∀ x, f (CuspidalHalfSpace.ofPoint x) = CuspidalHalfSpace.ofPoint (moebius g x))
    (hc : ∀ p, f (CuspidalHalfSpace.ofCusp p) = CuspidalHalfSpace.ofCusp ⟨_, h p⟩) :
    Continuous f := by
  have hl {α β : Type} (b : β) (S : Set α) (a : α) :
      (Sum.inl a : α ⊕ β) ∈ insert (Sum.inr b) (Sum.inl '' S) ↔ a ∈ S := by simp
  have hr {α β : Type} (b : β) (S : Set α) (c : β) :
      (Sum.inr c : α ⊕ β) ∈ insert (Sum.inr b) (Sum.inl '' S) ↔ c = b := by simp
  have hinv (p q : OnePoint ℂ) : moebiusAtInfinity g q = p ↔ q = moebiusAtInfinity g⁻¹ p := by
    simp only [moebiusAtInfinity, map_inv]
    exact eq_inv_smul_iff.symm
  have hx (x : UpperHalfSpace) (U : Set (CuspidalHalfSpace Γ')) :
      Sum.inl x ∈ f ⁻¹' U ↔ Sum.inl (moebius g x) ∈ U :=
    iff_of_eq (congrArg (· ∈ U) (hf x))
  have hp (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) (U : Set (CuspidalHalfSpace Γ')) :
      Sum.inr p ∈ f ⁻¹' U ↔ Sum.inr ⟨_, h p⟩ ∈ U :=
    iff_of_eq (congrArg (· ∈ U) (hc p))
  refine continuous_generateFrom_iff.2 ?_
  rintro U (⟨V, hV, rfl⟩ | ⟨k, p, hk, rfl⟩)
  · refine TopologicalSpace.GenerateOpen.basic _
      (Or.inl ⟨moebius g ⁻¹' V, hV.preimage (moebius g).continuous, ?_⟩)
    ext (x | q)
    · exact (hx _ _).trans ((Sum.inl_injective.mem_set_image (s := V) (a := moebius g x)).trans
        (Sum.inl_injective.mem_set_image (s := moebius g ⁻¹' V) (a := x)).symm)
    · exact (hp _ _).trans ⟨fun ⟨_, _, e⟩ => (nomatch e), fun ⟨_, _, e⟩ => (nomatch e)⟩
  · by_cases h' : IsParabolicFixedPoint Γ (moebiusAtInfinity g⁻¹ p.1)
    · refine TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨g⁻¹ * k, ⟨_, h'⟩, ?_, ?_⟩)
      · rw [← moebiusAtInfinity_comp, hk]
      · ext (x | q)
        · exact (hx _ _).trans ((hl _ _ _).trans
            ((mem_horoball_inv_mul g k x).symm.trans (hl _ _ _).symm))
        · exact (hp _ _).trans ((hr _ _ _).trans ((Subtype.ext_iff.trans (hinv _ _)).trans
            (Subtype.ext_iff.symm.trans (hr _ _ q).symm)))
    · refine TopologicalSpace.GenerateOpen.basic _
        (Or.inl ⟨horoball (g⁻¹ * k), isOpen_horoball _, ?_⟩)
      ext (x | q)
      · exact (hx _ _).trans ((hl _ _ _).trans ((mem_horoball_inv_mul g k x).symm.trans
          Sum.inl_injective.mem_set_image.symm))
      · refine (hp _ _).trans ⟨fun e => ?_, fun ⟨_, _, e⟩ => (nomatch e)⟩
        exact (h' ((hinv _ _).1 (Subtype.ext_iff.1 ((hr _ _ _).1 e)) ▸ q.2)).elim

/-- The continuous map that the Möbius transformation `g` induces on hyperbolic space with parabolic
fixed points adjoined, from the space of the group `Γ` to that of a group `Γ'` with `g Γ g⁻¹ ⊆ Γ'`:
on hyperbolic space it is the isometry `g`, and a parabolic fixed point of `Γ` is sent to its image
under the Möbius transformation at infinity, a parabolic fixed point of `Γ'`. Both spaces carry the
horoball topology.

For `Γ' = g Γ g⁻¹` this is a homeomorphism onto the space of the conjugate group. For `Γ' = Γ` and
`g` in `Γ` it is the action of the element `g` of `Γ` on the space, whose orbit space is the cusp
compactification of `H³/Γ`.

See more: standard notion (the action of the isometries on hyperbolic space with the parabolic fixed points adjoined)
See more: neumann-yang-bloch-invariants-hyperbolic p.9 ; neumann-yang-bloch-invariants-hyperbolic p.16
Convention: the second source has the action of `Γ` on the space, the case of `g` in `Γ = Γ'`; `g` is a matrix of `SL(2, ℂ)`, it and its negative inducing the same map; the groups may be any groups of isometries, discrete or not. -/
def cuspidalMap (g : SL(2, ℂ)) (h : ∀ γ ∈ Γ, moebius g * γ * (moebius g)⁻¹ ∈ Γ') :
    C(CuspidalHalfSpace Γ, CuspidalHalfSpace Γ') where
  toFun
    | Sum.inl x => CuspidalHalfSpace.ofPoint (moebius g x)
    | Sum.inr p => CuspidalHalfSpace.ofCusp
        ⟨moebiusAtInfinity g p.1, isParabolicFixedPoint_moebiusAtInfinity h p.2⟩
  continuous_toFun := continuous_of_moebius
    (fun p => isParabolicFixedPoint_moebiusAtInfinity h p.2) (fun _ => rfl) fun _ => rfl

/-- The inclusion of hyperbolic space into the space with the parabolic fixed points adjoined is
continuous. -/
private theorem continuous_ofPoint (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    Continuous (CuspidalHalfSpace.ofPoint (Γ := Γ)) := by
  have hl {α β : Type} (b : β) (S : Set α) :
      (Sum.inl ⁻¹' insert (Sum.inr b) (Sum.inl '' S) : Set α) = S := by ext; simp
  refine continuous_generateFrom_iff.2 ?_
  rintro U (⟨V, hV, rfl⟩ | ⟨k, p, -, rfl⟩)
  · exact (Set.preimage_image_eq V Sum.inl_injective).symm ▸ hV
  · exact (hl p (horoball k)).symm ▸ isOpen_horoball k

/-- The canonical map of a complete hyperbolic 3-manifold `X` to its cusp compactification, which
has one point more for each cusp. The structure `S` identifies `X` with the orbit space `H³/Γ`, and
a point of `X`, the orbit of a point `p` of hyperbolic space, is sent to the class of `p` in the
orbit space of hyperbolic space with the parabolic fixed points of `Γ`.

See more: neumann-extended-bloch-group p.41 ; neumann-yang-bloch-invariants-hyperbolic p.9
Convention: the manifold is given as an orbit space `H³/Γ` by a complete hyperbolic structure; as for the cusp compactification itself, the case of the source is that `Γ` preserves the orientation and has finite covolume. -/
def toCuspCompactification {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    C(X, CuspCompactification S.Γ) where
  toFun x := Quotient.lift (fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint p))
    (by rintro p q ⟨γ, h⟩; exact (Quot.sound ⟨γ.1, γ.2, h⟩).symm) (S.homeomorph x)
  continuous_toFun := by
    have h : Continuous fun p : UpperHalfSpace =>
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p) :=
      continuous_quot_mk.comp (continuous_ofPoint S.Γ)
    exact (h.quotient_lift _).comp S.homeomorph.continuous

end Published3

end
