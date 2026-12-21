import Lake
open Lake DSL
package «h9lower» where
  version := v!"0.1.0"
  precompileModules := true
-- Both proofs use the same rules. Lake compiles the 35 attack books separately in Cases.
lean_lib Renju where
  srcDir := "UpperProof"
  roots := #[`Renju, `Upper]
  globs := #[.one `Renju, .submodules `Renju, .submodules `Upper]

lean_lib Cases where
  srcDir := "UpperProof"


@[default_target]
lean_lib Lower
