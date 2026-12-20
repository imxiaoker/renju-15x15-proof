import Lake
open Lake DSL

package «renju35» where
  version := v!"0.1.0"
  precompileModules := (get_config? precompile) != some "false"

lean_lib Renju

lean_lib Cases

@[default_target]
lean_lib Upper
