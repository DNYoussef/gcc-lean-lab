import Lake
open Lake DSL

package "gcc-lean-lab" where
  version := v!"0.1.0"
  keywords := #["math"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
  ]

require "leanprover-community" / "mathlib" @ git "v4.28.0"

@[default_target]
lean_lib «GccLeanLab» where
  -- add any library configuration options here

/-- Grossman-Katz non-Newtonian calculi and related calculi (parts/gk). -/
@[default_target]
lean_lib GrossmanKatz where
  srcDir := "parts/gk"
  roots := #[`GrossmanKatz, `GKLogMetric, `GKResearchBridges, `GKRelatives, `GKResearchLab]
  globs := #[.andSubmodules `GrossmanKatz, .one `GKLogMetric, .one `GKResearchBridges,
    .andSubmodules `GKRelatives, .andSubmodules `GKResearchLab]
  leanOptions := #[{ name := `weak.linter.mathlibStandardSet, value := false }]

/-- Synergetics: Fuller's geometry and related geometry (parts/synergetics). -/
@[default_target]
lean_lib Synergetics where
  srcDir := "parts/synergetics"
  roots := #[`Synergetics]
  globs := #[.andSubmodules `Synergetics, .submodules `Fuller]
  leanOptions := #[{ name := `autoImplicit, value := false },
    { name := `weak.linter.mathlibStandardSet, value := false }]

/-- Cross-field collection; imports GrossmanKatz and Synergetics modules (parts/crossmath). -/
@[default_target]
lean_lib CrossMath where
  srcDir := "parts/crossmath"
  roots := #[`CrossMath, `Observations]
  globs := #[.andSubmodules `CrossMath, .andSubmodules `Observations]
  leanOptions := #[{ name := `weak.linter.mathlibStandardSet, value := false }]

/-- Theorems that join the other parts (parts/connections). -/
@[default_target]
lean_lib Connections where
  srcDir := "parts/connections"
  roots := #[`Connections]
  globs := #[.andSubmodules `Connections]
  leanOptions := #[{ name := `weak.linter.mathlibStandardSet, value := false }]

lean_exe «gccvectors» where
  root := `GccLeanLab.VectorGen
