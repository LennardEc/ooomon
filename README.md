# ooomon

An Isabelle/HOL formalization of out-of-order runtime monitoring for MFODL, built on the
AFP entry `MFODL_Monitor_Optimized`. It contains a verified out-of-order reference
monitor, exported to OCaml, and results on monitoring progress.

## Sessions

| Directory     | Session        | Contents |
|---------------|----------------|----------|
| `OOOMon`      | `OOOMonitor`   | Specification and correctness of the out-of-order monitor; code export |
| `Progress`    | `Progress`     | Refined trace model with per-event completion claims |
| `MinProgress` | `MinProgress`  | Progress notions and their correctness |
| `MinCore`     | `MinCore`      | Optimality and exactness of progress notions |
| `frontend`    | –              | OCaml command-line wrapper around the exported monitor |

`CROSS_SESSION_MANIFEST.md` lists definitions that are duplicated between sessions and
must be kept in sync.

## Building

Requires Isabelle2026 with the AFP registered.

```sh
isabelle build -d . OOOMonitor     # or Progress, MinProgress, MinCore
isabelle build -e -d . OOOMonitor  # also exports the OCaml code
```

## Running the monitor

The frontend needs the opam packages `zarith` and `stdlib-shims`:

```sh
cd frontend && ./build.sh
./ooomon -formula policy.pol -log trace.log
```

See `frontend/README.md` for the policy syntax and input formats.
