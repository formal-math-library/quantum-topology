import Canon.RepresentationTheory.Endoscopy.Transfer
import Mathlib.GroupTheory.GroupExtension.Defs

noncomputable section
namespace Endoscopy

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} (ρG : W →* MulAut Ghat)
  {L : Type*} [Group L] [TopologicalSpace L]
/-- An L-homomorphism `ρ : ᴸG' → ᴸG` (A.1), `ᴸG' = Ĝ' ⋊ W`, `Ĝ' ≤ GL_m(ℂ)`: a homomorphism
over `W`, continuous for the product topologies, whose restriction to `Ĝ'` is algebraic (its
entries are polynomials in the entries of `h` and `det(h)⁻¹`). The cited passage goes on to
attach further structure to `ρ`; only the homomorphism and these conditions are recorded here.
See more: clay-harmonic-analysis-trace-formula, Appendix, (A.1), p. 251.
Catalogue: nt-def-langlands-functoriality-l-homomorphism-of-l-groups. -/
structure LHomomorphism {m : ℕ} {Hhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)}
    (ρH : W →* MulAut Hhat) where
  /-- The homomorphism `ᴸG' → ᴸG`. -/
  toHom : Hhat ⋊[ρH] W →* Ghat ⋊[ρG] W
  /-- `ρ` commutes with the projections onto `W`. -/
  right_toHom : ∀ x, (toHom x).right = x.right
  /-- `ρ` is continuous for the product topologies of `Ĝ' × W` and `Ĝ × W`. -/
  continuous_toHom : Continuous fun x : Hhat × W =>
    ((toHom ⟨x.1, x.2⟩).left, (toHom ⟨x.1, x.2⟩).right)
  /-- On `Ĝ'`, `ρ` is a morphism of algebraic groups. -/
  isRegular : ∃ P : Fin n → Fin n → MvPolynomial (Option (Fin m × Fin m)) ℂ, ∀ h i j,
    (((toHom (.inl h)).left : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
      MvPolynomial.eval (fun o => o.elim
        (((Matrix.GeneralLinearGroup.det (h : Matrix.GeneralLinearGroup (Fin m) ℂ))⁻¹ : ℂˣ) : ℂ)
        fun k => ((h : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) k.1 k.2)
        (P i j)

/-- `φ : L → ᴸG` is a Langlands parameter (`L` the local Langlands group, `pr : L → W`; `irr` the
Levis `ᴸM ≤ ᴸG` not L-groups of Levis of `G`, `∅` for `G` quasi-split): continuous, over `W`,
semisimple (`φ(x) ∈ Ĝ` semisimple when it acts trivially on `Ĝ`: Borel's condition), relevant.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 210.
See more: arthur-intro-trace-formula, p. 210, prose.
Catalogue: nt-def-langlands-parameter. -/
def IsLanglandsParameter (pr : L →* W) (irr : Set (Subgroup (Ghat ⋊[ρG] W)))
    (φ : L →* Ghat ⋊[ρG] W) : Prop :=
  Continuous (fun x => ((φ x).left, (φ x).right)) ∧ (∀ x, (φ x).right = pr x) ∧
    (∀ x, ρG (φ x).right = 1 → Module.End.IsSemisimple (Matrix.toLin'
      (((φ x).left : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))) ∧
    ∀ M ∈ irr, ¬ φ.range ≤ M

/-- `Φ(G)`: the `Ĝ`-conjugacy classes of Langlands parameters.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 210.
See more: arthur-intro-trace-formula, p. 210, prose.
Catalogue: nt-def-langlands-parameter. -/
def LanglandsParameters (pr : L →* W) (irr : Set (Subgroup (Ghat ⋊[ρG] W))) : Type _ :=
  Quot fun φ ψ : {φ // IsLanglandsParameter ρG pr irr φ} =>
    ∃ g : Ghat, ∀ x, ψ.1 x = .inl g * φ.1 x * .inl g⁻¹

/-- `Z(Ĝ)^Γ`: the centre of `Ĝ` fixed by the `L`-action.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211 (R-group).
Catalogue: nt-con-centralizer-of-an-l-parameter. -/
def invariantCenter : Subgroup Ghat :=
  Subgroup.center Ghat ⊓ ⨅ w, MonoidHom.eqLocus (ρG w).toMonoidHom (MonoidHom.id Ghat)

variable {ρG}

/-- `S_φ`: the centralizer in `Ĝ` of the image of `φ : L → ᴸG`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211 (R-group).
Catalogue: nt-con-centralizer-of-an-l-parameter. -/
def parameterCentralizer (φ : L →* Ghat ⋊[ρG] W) : Subgroup Ghat :=
  (Subgroup.centralizer (Set.range φ)).comap SemidirectProduct.inl

/-- `S̄_φ = π₀(S_φ / Z(Ĝ)^Γ) = S_φ / S_φ° Z(Ĝ)^Γ` (`S_φ°` for the complex topology).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211 (R-group).
Catalogue: nt-con-centralizer-of-an-l-parameter. -/
abbrev ParameterComponentGroup (φ : L →* Ghat ⋊[ρG] W) : Type _ :=
  parameterCentralizer φ ⧸ Subgroup.normalClosure
    ((Subgroup.connectedComponentOfOne (parameterCentralizer φ) : Set (parameterCentralizer φ)) ∪
      (invariantCenter ρG).subgroupOf (parameterCentralizer φ))

/-- `R_φ`: `S̄_φ` modulo the components `s` acting on `(S_φ / Z(Ĝ)^Γ)°` as an inner automorphism
`Int(t)`, `t ∈ S_φ°` (equality modulo `Z(Ĝ)^Γ`).
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211 (R-group).
Catalogue: nt-con-centralizer-of-an-l-parameter. -/
abbrev RGroup (φ : L →* Ghat ⋊[ρG] W) : Type _ :=
  parameterCentralizer φ ⧸ Subgroup.normalClosure {s | ∃ t ∈ Subgroup.connectedComponentOfOne
    (parameterCentralizer φ), ∀ x ∈ Subgroup.connectedComponentOfOne (parameterCentralizer φ),
      (((s * x * s⁻¹)⁻¹ * (t * x * t⁻¹) : parameterCentralizer φ) : Ghat) ∈ invariantCenter ρG}

/-- `φ` is elliptic (discrete): `S_φ° ⊆ Z(Ĝ)^Γ`, i.e. the image of `φ` lies in no proper Levi `ᴸM`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
def IsEllipticHom (φ : L →* Ghat ⋊[ρG] W) : Prop :=
  ∀ s ∈ Subgroup.connectedComponentOfOne (parameterCentralizer φ), (s : Ghat) ∈ invariantCenter ρG

variable (ρG) in
/-- `Φ_temp(G)`: the classes of Langlands parameters `φ` whose projection to `Ĝ` has relatively
compact image (the closure of the range is compact) in `Ĝ`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
def temperedParameters (pr : L →* W) (irr : Set (Subgroup (Ghat ⋊[ρG] W))) :
    Set (LanglandsParameters ρG pr irr) :=
  {Φ | ∃ φ, Quot.mk _ φ = Φ ∧ IsCompact (closure (Set.range fun x => (φ.1 x).left))}

variable (ρG) in
/-- `Φ_2(G)`: classes of elliptic parameters; `Φ_temp,2(G) = Φ_temp(G) ∩ Φ_2(G)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 211.
See more: arthur-intro-trace-formula, §28, unnumbered, p. 211.
Catalogue: nt-def-elliptic-discrete-langlands-parameter. -/
def discreteParameters (pr : L →* W) (irr : Set (Subgroup (Ghat ⋊[ρG] W))) :
    Set (LanglandsParameters ρG pr irr) :=
  {Φ | ∃ φ, Quot.mk _ φ = Φ ∧ IsEllipticHom φ.1}

variable {V Φ' T : Type*} [AddCommGroup V] [Module ℂ V]
/-- (28.2) `Δ_{G'}(φ', τ)`, `φ' ∈ Φ_2(G'⁺, ζ'⁺)`, `τ ∈ T_ell(G, ζ)`: on `V = H_cusp(G, ζ)` the forms
`fG τ = f_G(τ)` are linearly independent and `f'(φ') = tr φ'` lies in their span; `Δ_{G'}(φ', ·)` is
the unique finitely supported family with `f'(φ') = Σ_τ Δ_{G'}(φ', τ) f_G(τ)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.2), p. 209.
See more: arthur-intro-trace-formula, equation (28.2), p. 209, with extension in the next paragraph.
Catalogue: nt-def-spectral-transfer-factor. -/
def spectralTransferFactor (fG : T → Module.Dual ℂ V) (hfG : LinearIndependent ℂ fG)
    (tr : Φ' → Module.Dual ℂ V) (htr : ∀ φ', tr φ' ∈ Submodule.span ℂ (Set.range fG))
    (φ' : Φ') : T →₀ ℂ :=
  hfG.repr ⟨tr φ', htr φ'⟩

/-- General `Δ_{G'}(φ', τ)`, `φ' = (M'₀, φ'_M)`, `τ = (M, τ_M)` elliptic on Levis: `0` unless `M'₀`
is elliptic endoscopic `e` for `M` (`ident M'₀ M = some e`), else `Σ_{w ∈ W(M)} Δ_M^e(φ'_M, wτ_M)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.2), p. 209.
See more: arthur-intro-trace-formula, equation (28.2), p. 209, with extension in the next paragraph.
Catalogue: nt-def-spectral-transfer-factor. -/
def spectralTransferFactorExt {ℳ' ℳ : Type*} {E : ℳ' → ℳ → Type*} {Φ₂ : ℳ' → Type*}
    {T₂ W₂ : ℳ → Type*} [∀ M, Group (W₂ M)] [∀ M, Fintype (W₂ M)] [∀ M, MulAction (W₂ M) (T₂ M)]
    (ident : ∀ M' M, Option (E M' M)) (ΔM : ∀ {M' M}, E M' M → Φ₂ M' → T₂ M → ℂ)
    (φ' : Σ M', Φ₂ M') (τ : Σ M, T₂ M) : ℂ :=
  (ident φ'.1 τ.1).elim 0 fun e => ∑ w : W₂ τ.1, ΔM e φ'.2 (w • τ.2)

/-- `f'_gr(φ') = Σ_{τ ∈ T(G, ζ)} Δ_{G'}(φ', τ) f_G(τ)` for `f ∈ V = H(G, ζ)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered, p. 209.
See more: arthur-intro-trace-formula, p. 209, prose, unnumbered.
Catalogue: nt-con-the-spectral-transfer-f-gr-of-a-general-function-f. -/
def gradedTransfer (Δ : Φ' → T →₀ ℂ) (fG : T → Module.Dual ℂ V) (f : V) (φ' : Φ') : ℂ :=
  (Δ φ').sum fun τ c => c * fG τ f

/-- The multiplicities `d_φ(π)` of the tempered parameters `φ ∈ Φ_temp(G, ζ)`, which give the
L-packets `Π_φ` (`lPacket`). Here `X = Φ(G, ζ)` is the set of parameters with central character `ζ`
(`parametersWithCentralCharacter`), `Pt = Π_temp(G, ζ)`, `Pt₂ = Π_temp,2(G, ζ)` is the set of the
square-integrable members of `Pt`, `Θ π` is the character of `π` on `Γ_reg(G)`, and `st` is stable
conjugacy.

The source expects canonical functions `d_φ` and names the properties `stable`, `existsUnique` and
`mem_discreteParameters`. Without `ne_zero` and `minimal`, which it does not name, a packet could be
empty or a union of packets. All together they determine the set of packets, and the `d_φ(π)` on
each packet up to a common factor. They do not determine which packet belongs to which `φ`: the
correspondence that the source expects has further properties.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (conjectural; eq. 28.5), p. 211.
Catalogue: nt-def-l-packet-local-langlands-packet. -/
structure StableMultiplicity {pr : L →* W} {irr : Set (Subgroup (Ghat ⋊[ρG] W))}
    (X : Set (LanglandsParameters ρG pr irr)) {Pt Γr : Type*} (Pt₂ : Set Pt) (Θ : Pt → Γr → ℂ)
    (st : Γr → Γr → Prop) where
  /-- `d_φ`. -/ d : ↥(temperedParameters ρG pr irr ∩ X) → Pt →₀ ℕ
  /-- `S(φ, γ) = Σ_π d_φ(π) Θ_π(γ)` has the same value at `γ` and `γ'`, if these are stably
  conjugate. -/
  stable : ∀ φ γ γ', st γ γ' →
    ((d φ).sum fun π k => (k : ℂ) * Θ π γ) = (d φ).sum fun π k => (k : ℂ) * Θ π γ'
  /-- Every `π` lies in exactly one packet. -/
  existsUnique : ∀ π, ∃! φ, 0 < d φ π
  /-- The packets of the discrete parameters consist of the square-integrable `π`. -/
  mem_discreteParameters : ∀ φ π, 0 < d φ π → (φ.1 ∈ discreteParameters ρG pr irr ↔ π ∈ Pt₂)
  /-- No packet is empty. -/
  ne_zero : ∀ φ, d φ ≠ 0
  /-- A stable combination `Σ_π c_π Θ_π` of characters is on each packet a multiple of `d_φ`. -/
  minimal : ∀ c : Pt →₀ ℂ, (∀ γ γ', st γ γ' →
    (c.sum fun π z => z * Θ π γ) = c.sum fun π z => z * Θ π γ') →
      ∀ φ, ∃ z : ℂ, ∀ π, 0 < d φ π → c π = z * d φ π

/-- The L-packet `Π_φ = {π ∈ Π_temp(G, ζ) | d_φ(π) > 0}`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (conjectural; eq. 28.5), p. 211.
Catalogue: nt-def-l-packet-local-langlands-packet. -/
def StableMultiplicity.lPacket {pr : L →* W} {irr : Set (Subgroup (Ghat ⋊[ρG] W))}
    {X : Set (LanglandsParameters ρG pr irr)} {Pt Γr : Type*} {Pt₂ : Set Pt} {Θ : Pt → Γr → ℂ}
    {st : Γr → Γr → Prop} (m : StableMultiplicity X Pt₂ Θ st)
    (φ : ↥(temperedParameters ρG pr irr ∩ X)) : Finset Pt :=
  (m.d φ).support

/-- (28.8) `⟨s, π⟩_{π₁} = Δ_{G'}(φ', π) Δ_{G'}(φ', π₁)⁻¹` (`Δ s π`, `s ∈ S̄_φ` from `G'`), `π₁` a
base point; for `G` quasi-split, `π ↦ ⟨·, π⟩` is expected to biject `Π_φ` onto `Irr(S̄_φ)`.
See more: clay-harmonic-analysis-trace-formula, §28, unnumbered (eq. 28.8), p. 212.
Catalogue: nt-def-langlands-shelstad-packet-character-correspondence. -/
def packetPairing {Pt : Type*} {φ : L →* Ghat ⋊[ρG] W} (Δ : ParameterComponentGroup φ → Pt → ℂ)
    (π₁ : Pt) (s : ParameterComponentGroup φ) (π : Pt) : ℂ :=
  Δ s π * (Δ s π₁)⁻¹

/-- `ρ : G'^ → ᴸG` is an elliptic L-embedding, `G'^` an extension `e` of `W` by `Ĝ' ≤ GL_m(ℂ)`, as
the L-homomorphisms of (A.1): injective; continuous for the topology of `Ĝ' × W` carried to `G'^` by
`(h, w) ↦ h σ(w)` (`σ` a section of `G'^ → W`; for `ᴸG'`, `σ = inr`, the product topology); over
`W`; elliptic; on `Ĝ'` algebraic (entries polynomials in the entries of `h` and `det(h)⁻¹`).
See more: clay-harmonic-analysis-trace-formula, (A.1)*, p. 256.
See more: arthur-intro-trace-formula, equation (A.1)*, p. 256.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
def IsEllipticLEmbedding {m : ℕ} {Hhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)}
    {E : Type*} [Group E] (e : GroupExtension Hhat E W) (σ : e.Section)
    (ρ : E →* Ghat ⋊[ρG] W) : Prop :=
  Function.Injective ρ ∧ Continuous (fun x : Hhat × W =>
      ((ρ (e.inl x.1 * σ x.2)).left, (ρ (e.inl x.1 * σ x.2)).right)) ∧
    (∀ x, (ρ x).right = e.rightHom x) ∧ IsEllipticHom ρ ∧
    ∃ P : Fin n → Fin n → MvPolynomial (Option (Fin m × Fin m)) ℂ, ∀ h i j,
      (((ρ (e.inl h)).left : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
        MvPolynomial.eval (fun o => o.elim
          (((Matrix.GeneralLinearGroup.det (h : Matrix.GeneralLinearGroup (Fin m) ℂ))⁻¹ : ℂˣ) : ℂ)
          fun k => ((h : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) k.1 k.2)
          (P i j)

variable (ρG) in
/-- (A.1)*: `Ĝ`-orbits of elliptic L-embeddings `G'^ → ᴸG`, `G'^` an extension `1 → Ĝ' → G'^ → W`
(`Ĝ' ≤ GL_m(ℂ)`, topologised by the section `σ`), admitting an L-embedding into `ᴸG'⁺ = Ĝ'⁺ ⋊ W`
(`G'⁺ → G'` a z-extension).
See more: clay-harmonic-analysis-trace-formula, (A.1)*, p. 256.
See more: arthur-intro-trace-formula, equation (A.1)*, p. 256.
Catalogue: nt-con-refined-elliptic-l-embeddings-via-z-extensions. -/
def EllipticLEmbeddings {m : ℕ} {Hhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)}
    {E Nplus : Type*} [Group E] [Group Nplus] {ρplus : W →* MulAut Nplus}
    (e : GroupExtension Hhat E W) (σ : e.Section)
    (_he : ∃ ψ : E →* Nplus ⋊[ρplus] W, Function.Injective ψ ∧ ∀ x, (ψ x).right = e.rightHom x) :
    Type _ :=
  Quot fun ρ ρ' : {ρ : E →* Ghat ⋊[ρG] W // IsEllipticLEmbedding e σ ρ} =>
    ∃ g : Ghat, ∀ x, ρ'.1 x = .inl g * ρ.1 x * .inl g⁻¹

end Endoscopy
