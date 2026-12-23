/-
The p-complex of the module maps between two p-DG modules.
-/
import Canon.Lemmas.Links3.PDG.HomogeneousMaps
import Canon.Published3.PDG.Ground

/-!
# The maps between two p-DG modules as a p-complex

The finite sums of homogeneous maps of `A`-modules between two p-DG modules over `A` are a
p-complex `HOM_A(M, N)`, with the differential `f ↦ ∂ ∘ f - f ∘ ∂`.  Over the ground ring these are
the maps between two p-complexes.

## Main definition

* `Published3.PDG.homComplex M N`: the p-complex `HOM_A(M, N)`.
-/

noncomputable section

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ} (M N : PDG.Mod A)

/-- The maps of `A`-modules from `M` to `N` that raise the degrees by `i`. -/
def mapsOfDegree (i : ℤ) : Submodule k (M.carrier →ₗ[A.carrier] N.carrier) where
  carrier := {f | ∀ j, ∀ m ∈ M.grading j, f m ∈ N.grading (j + i)}
  add_mem' hf hg j m hm := add_mem (hf j m hm) (hg j m hm)
  zero_mem' j _ _ := zero_mem (N.grading (j + i))
  smul_mem' c _ hf j m hm := Submodule.smul_mem _ c (hf j m hm)

/-- The finite sums of homogeneous maps of `A`-modules from `M` to `N`. -/
def gradedHom : Submodule k (M.carrier →ₗ[A.carrier] N.carrier) :=
  ⨆ i, mapsOfDegree M N i

/-- The pieces of the grading of the finite sums of homogeneous maps. -/
def gradedHom.grading (i : ℤ) : Submodule k (gradedHom M N) :=
  (mapsOfDegree M N i).comap (gradedHom M N).subtype

/-- The homogeneous maps are a grading of their finite sums. -/
theorem isInternal_gradedHom : DirectSum.IsInternal (gradedHom.grading M N) :=
  Submodule.isInternal_comap_iSup fun i => Submodule.disjoint_def.2 fun f hf hf' => by
    have := LinearMap.eq_zero_of_degrees (k := k) (P := mapsOfDegree M N)
      (LinearMap.restrictScalarsₗ k A.carrier M.carrier N.carrier k)
      M.isInternal.submodule_iSup_eq_top N.isInternal.submodule_iSupIndep
      (fun i f hf j m hm => hf j m hm) hf hf'
    exact LinearMap.restrictScalars_injective k this

/-- The map `f ↦ ∂ ∘ f - f ∘ ∂` on the maps of `A`-modules.  Its values are linear over `A` by the
Leibniz rules. -/
def commutator :
    (M.carrier →ₗ[A.carrier] N.carrier) →ₗ[k] M.carrier →ₗ[A.carrier] N.carrier where
  toFun f :=
    { toFun := fun m => N.d (f m) - f (M.d m)
      map_add' := fun m n => by simp only [map_add, add_sub_add_comm]
      map_smul' := fun a m => by
        simp only [map_smul, map_add, M.leibniz, N.leibniz, add_sub_add_left_eq_sub, smul_sub,
          RingHom.id_apply] }
  map_add' f g := LinearMap.ext fun m => by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_sub_add_comm]
  map_smul' c f := LinearMap.ext fun m => by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_sub,
      RingHom.id_apply]

variable {M N} in
/-- The differential of a map of degree `i` has degree `i + δ`. -/
theorem commutator_mem {i : ℤ} {f : M.carrier →ₗ[A.carrier] N.carrier}
    (hf : f ∈ mapsOfDegree M N i) : commutator M N f ∈ mapsOfDegree M N (i + δ) := by
  intro j m hm
  refine sub_mem ?_ ?_
  · rw [← add_assoc]
    exact N.map_mem _ _ (hf j m hm)
  · rw [show j + (i + δ) = j + δ + i by ring]
    exact hf _ _ (M.map_mem _ _ hm)

/-- The differential `f ↦ ∂ ∘ f - f ∘ ∂` on the finite sums of homogeneous maps. -/
def gradedHom.d : gradedHom M N →ₗ[k] gradedHom M N :=
  (commutator M N).restrict fun f hf => by
    have h : gradedHom M N ≤ (gradedHom M N).comap (commutator M N) :=
      iSup_le fun i _ hf => Submodule.mem_iSup_of_mem (i + δ) (commutator_mem hf)
    exact h hf

/-- The differential is `p`-nilpotent. -/
theorem gradedHom.d_pow [Fact p.Prime] [CharP k p] : gradedHom.d M N ^ p = 0 :=
  LinearMap.pow_eq_zero_of_commutator Fact.out (CharP.cast_eq_zero k p) M.pow_eq_zero N.pow_eq_zero
    (c := (LinearMap.restrictScalarsₗ k A.carrier M.carrier N.carrier k).comp
      (gradedHom M N).subtype)
    ((LinearMap.restrictScalars_injective k).comp Subtype.val_injective) fun _ => rfl

/-- **The p-complex** `HOM_A(M, N)` of two p-DG modules `M` and `N` over `A`: its elements are the
finite sums of homogeneous maps of `A`-modules `f : M → N`, its piece of degree `i` consists of the
maps that raise the degrees by `i`, and its differential is `(∂ f)(m) = ∂ (f m) - f (∂ m)`.

See more: khovanov-qi-approach-categorification-some p.18
See more: qi-hopfological-algebra p.15
Convention: `k` is any commutative ring of characteristic `p` and `δ` any degree; in the source `k` is a field and `δ = 2`. -/
def homComplex [Fact p.Prime] [CharP k p] : PDG.Mod (ground k p δ) where
  carrier := gradedHom M N
  isModule := inferInstanceAs (Module k (gradedHom M N))
  isScalarTower := inferInstanceAs (IsScalarTower k k (gradedHom M N))
  grading := gradedHom.grading M N
  d := gradedHom.d M N
  isInternal := isInternal_gradedHom M N
  smul_mem i j (c : k) f hc hf := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [zero_add]
      exact Submodule.smul_mem _ c hf
    · have h0 : c = 0 := (Submodule.mem_bot k).1 ((if_neg hi : (if i = 0 then ⊤ else ⊥) = (⊥ :
        Submodule k k)) ▸ hc)
      rw [h0]
      exact (zero_smul k f).symm ▸ zero_mem _
  map_mem _ _ hf := commutator_mem hf
  leibniz (c : k) f := ((map_smul (gradedHom.d M N) c f).trans (zero_add _).symm).trans
    (congrArg (· + c • gradedHom.d M N f) (zero_smul k f).symm)
  pow_eq_zero := gradedHom.d_pow M N

end Published3.PDG
