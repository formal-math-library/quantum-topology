import Canon.RepresentationTheory.GeometricLanglands.Oper.Miura
import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section

universe u

open scoped PowerSeries LaurentSeries TensorProduct

open CategoryTheory

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- A `B⁻`-reduction on `D` compatible with `∇ = ∂ₜ + t⁻¹Q`: a line `L ⊆ k⟦t⟧²` with a unimodular
generator (a `D`-point of `G/B⁻ = ℙ¹`) such that `t∇_{∂ₜ} w = t∂ₜw + Qw ∈ L` for `w ∈ L`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, unnumbered.
Catalogue: rt-def-four-models-miura-opers-nilpotent-singularities. -/
def IsLogHorizontalLine (Q : Matrix (Fin 2) (Fin 2) k⟦X⟧) (L : Submodule k⟦X⟧ (Fin 2 → k⟦X⟧)) :
    Prop :=
  (∃ v : Fin 2 → k⟦X⟧, IsCoprime (v 0) (v 1) ∧ L = Submodule.span k⟦X⟧ {v}) ∧
    ∀ w ∈ L, (fun i => PowerSeries.X * PowerSeries.derivative k (w i)) + Q.mulVec w ∈ L

variable {P : Type*} [AddAction k⟦X⟧ P]

/-- `N⟦t⟧`-gauge equivalence of Miura data `(Q, L)`, `L` compatible with `∂ₜ + t⁻¹Q` and in
`S`: `a ∈ k⟦t⟧` sends `(Q, L)` to `(a +ᵥ Q, g_a L)`, `g_a = (1, a; 0, 1)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, unnumbered.
Catalogue: rt-def-four-models-miura-opers-nilpotent-singularities. -/
def logMiuraSetoid (form : P → Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (S : Set (Submodule k⟦X⟧ (Fin 2 → k⟦X⟧))) :
    Setoid {x : P × Submodule k⟦X⟧ (Fin 2 → k⟦X⟧) // IsLogHorizontalLine (form x.1) x.2 ∧ x.2 ∈ S}
    where
  r x y := ∃ a : k⟦X⟧, a +ᵥ x.1.1 = y.1.1 ∧ y.1.2 = x.1.2.map (Matrix.mulVecLin !![1, a; 0, 1])
  iseqv := by
    have hg (a b : k⟦X⟧) : (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![1, b; 0, 1] =
        !![1, a + b; 0, 1] := by
      rw [Matrix.mul_fin_two]; congr 1; simp only [mul_one, one_mul, mul_zero, zero_mul,
        add_zero, zero_add, add_comm]
    have h0 : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) = 1 := Matrix.one_fin_two.symm
    refine ⟨fun x => ⟨0, zero_vadd _ _, by rw [h0, Matrix.mulVecLin_one, Submodule.map_id]⟩,
      fun {x y} ⟨a, h1, h2⟩ => ⟨-a, by rw [← h1, neg_vadd_vadd], ?_⟩,
      fun {x y z} ⟨a, h1, h2⟩ ⟨b, h3, h4⟩ => ⟨b + a, by rw [add_vadd, h1, h3], ?_⟩⟩
    · rw [h2, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, hg, neg_add_cancel, h0,
        Matrix.mulVecLin_one, Submodule.map_id]
    · rw [h4, h2, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, hg]

variable (k) in
/-- Model 1, `MOp_𝔤^nilp`: classes of `(Q, L)`, `Q` a nilpotent oper form (`∂ₜ + t⁻¹Q`, `Q₁₀ = t`)
and `L` a `B⁻`-reduction of its bundle on all of `D` compatible with `∇`, modulo `N⟦t⟧`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, unnumbered.
Catalogue: rt-def-four-models-miura-opers-nilpotent-singularities. -/
def NilpMiuraOpers : Type u :=
  Quotient (logMiuraSetoid (NilpOperForm.form (k := k) (m := 0)) Set.univ)

variable (k) in
/-- Model 2, `MOp_𝔤^RS ×_{Op_𝔤^RS} Op_𝔤^nilp`: a Miura oper with regular singularity (an RS oper
form `N`, `N₁₀ = 1`, with a compatible `B⁻`-reduction `L` on `D`, modulo `N⟦t⟧`) whose oper is
`δ(χ)` for a nilpotent oper `χ` (`δ` conjugates by `ρ̌(t)`).
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, unnumbered.
Catalogue: rt-def-four-models-miura-opers-nilpotent-singularities. -/
def regSingMiuraNilpOpers [Invertible (2 : k)] : Type u :=
  Function.Pullback
    (Quotient.lift (s := logMiuraSetoid (PoleOperForm.form (k := k) (n := 1)) Set.univ)
      (fun x => (Quotient.mk _ x.1.1 : PoleOrderOpers k 1))
      (by rintro _ _ ⟨a, h, -⟩; exact (Quotient.sound (s := AddAction.orbitRel _ _) ⟨a, h⟩).symm))
    fun χ : NilpOpers k => (CoweightNilpOpers.toRegSing χ).1

variable (k) in
/-- Model 3, `MOp^RS_{𝔤,gen} ×_{Op_𝔤^RS} Op_𝔤^nilp`: as model 2, with `L` in generic position
with `F_B = k⟦t⟧e₀` on all of `D` (`L ⊕ k⟦t⟧e₀ = k⟦t⟧²`).
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, unnumbered.
Catalogue: rt-def-four-models-miura-opers-nilpotent-singularities. -/
def genericRegSingMiuraNilpOpers [Invertible (2 : k)] : Type u :=
  Function.Pullback
    (Quotient.lift (s := logMiuraSetoid (PoleOperForm.form (k := k) (n := 1))
        {L | IsCompl L (Submodule.span k⟦X⟧ {(Pi.single 0 1 : Fin 2 → k⟦X⟧)})})
      (fun x => (Quotient.mk _ x.1.1 : PoleOrderOpers k 1))
      (by rintro _ _ ⟨a, h, -⟩; exact (Quotient.sound (s := AddAction.orbitRel _ _) ⟨a, h⟩).symm))
    fun χ : NilpOpers k => (CoweightNilpOpers.toRegSing χ).1

variable (k) in
/-- Model 4, `MOp_{𝔤,gen}(D×) ×_{Op_𝔤(D×)} Op_𝔤^nilp`, `MOp_{𝔤,gen}(D×) = Conn_H(ω^ρ̌_{D×}) = k⸨t⸩`
mapping to `Op_𝔤(D×)` by the Miura transformation, `Op^nilp` by `β : Q ↦ ∂ₜ + t⁻¹Q`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, unnumbered.
Catalogue: rt-def-four-models-miura-opers-nilpotent-singularities. -/
def laurentMiuraNilpOpers : Type u :=
  Function.Pullback (miuraTransformationLaurent (k := k)) (CoweightNilpOpers.toLaurent (m := 0))

/-- The Bruhat cell `B·w⁻¹·B⁻/B⁻ ⊆ G/B⁻ = ℙ¹` on `R`-points: lines `L ⊆ R²` in position
`j = w⁻¹(1)` to the flag `F₀ = Re₀ ⊂ F₁ = R²` of `B`, `F_j = {v | v_i = 0, i > j}`: `L ⊆ F_j`,
`L + F_{j-1} = F_j`. `w = 1`: the open cell (`v₁` a unit); `w = s`: the point `[e₀]`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, p. 34, unnumbered.
Catalogue: rt-def-w-stratum-mop-g-nilp-w-mop-g-nilp-formal-thickening. -/
def bruhatCell (R : Type*) [CommRing R] (w : Equiv.Perm (Fin 2)) : Set (Submodule R (Fin 2 → R)) :=
  {L | L ≤ Submodule.pi {i | w⁻¹ 1 < i} (fun _ => ⊥) ∧
    L ⊔ Submodule.pi {i | w⁻¹ 1 ≤ i} (fun _ => ⊥) = Submodule.pi {i | w⁻¹ 1 < i} (fun _ => ⊥)}

/-- `MOp_𝔤^{nilp,w} = Op^nilp ×_{𝔫/B} ñ^w/B ⊆ MOp_𝔤^nilp` (via Cor. 3.6.3's `(Q, L) ↦ (Q(0), L(0))`):
the classes with a representative whose fibre `L(0) = span_k {v(0) | v ∈ L}` is in the cell `w`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, p. 34, unnumbered.
Catalogue: rt-def-w-stratum-mop-g-nilp-w-mop-g-nilp-formal-thickening. -/
def NilpMiuraOpers.stratum (w : Equiv.Perm (Fin 2)) : Set (NilpMiuraOpers k) :=
  {x | ∃ y, Quotient.mk _ y = x ∧ Submodule.span k
    ((fun v i => PowerSeries.constantCoeff (v i)) '' (y.1.2 : Set (Fin 2 → k⟦X⟧))) ∈ bruhatCell k w}

/-- `MOp_𝔤^{nilp,w,th} = Op^nilp ×_{𝔫/B} ñ^{w,th}/B` on `k`-points, `ñ^{w,th}` the formal
neighbourhood of `ñ^w` in `ñ`: classes with a representative whose fibre `L(0)`, reduced to
`k_red = k ⧸ nilradical k`, is in the cell `w`.
See more: frenkel-gaitsgory-local-geometric-langlands, §3.6, p. 34, unnumbered.
Catalogue: rt-def-w-stratum-mop-g-nilp-w-mop-g-nilp-formal-thickening. -/
def NilpMiuraOpers.thickenedStratum (w : Equiv.Perm (Fin 2)) : Set (NilpMiuraOpers k) :=
  {x | ∃ y, Quotient.mk _ y = x ∧ Submodule.span (k ⧸ nilradical k)
    ((fun v i => Ideal.Quotient.mk (nilradical k) (PowerSeries.constantCoeff (v i))) ''
      (y.1.2 : Set (Fin 2 → k⟦X⟧))) ∈ bruhatCell (k ⧸ nilradical k) w}

end AlgebraicGeometry

namespace ModuleCat

variable (U z V₀ : Type u) [Ring U] [CommRing z] [AddCommGroup V₀] [Module U V₀] [Module z V₀]
  [SMulCommClass z U V₀]

/-- `F = Hom_{ĝc}(V₀, -) : ĝc-mod → z-mod`, `z` acting through `V₀`: `(c • φ)(v) = φ(c • v)`.
See more: frenkel-langlands-loop-groups, §10.3.3, unnumbered, p. 321.
Catalogue: rt-con-functors-f-g-between-c-modreg-g-t-z-mod. -/
def vacuumHomFunctor : ModuleCat.{u} U ⥤ ModuleCat.{u} z :=
  letI : SMulCommClass U z V₀ := SMulCommClass.symm z U V₀
  letI : ∀ (M : Type u) [AddCommGroup M] [Module U M], Module z (V₀ →ₗ[U] M) :=
    fun _ _ _ => Module.compHom _ (show z →+* DomMulAct z from
      { toFun := DomMulAct.mk
        map_one' := rfl
        map_mul' := fun a b => by rw [mul_comm]; rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
  { obj M := ModuleCat.of z (V₀ →ₗ[U] M)
    map f := ModuleCat.ofHom
      { toFun φ := f.hom.comp φ
        map_add' φ ψ := LinearMap.comp_add φ ψ f.hom
        map_smul' _ _ := rfl }
    map_id _ := rfl
    map_comp _ _ := rfl }

/-- `G = V₀ ⊗_z - : z-mod → ĝc-mod`, `ĝc` acting on the factor `V₀`.
See more: frenkel-langlands-loop-groups, §10.3.3, unnumbered, p. 321.
Catalogue: rt-con-functors-f-g-between-c-modreg-g-t-z-mod. -/
def vacuumTensorFunctor : ModuleCat.{u} z ⥤ ModuleCat.{u} U where
  obj N := ModuleCat.of U (V₀ ⊗[z] N)
  map f := ModuleCat.ofHom
    { toFun := LinearMap.lTensor V₀ f.hom
      map_add' := map_add _
      map_smul' a x := by
        induction x using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul v n => simp only [TensorProduct.smul_tmul', LinearMap.lTensor_tmul, RingHom.id_apply]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => by simp)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => by simp [LinearMap.lTensor_comp])

end ModuleCat
