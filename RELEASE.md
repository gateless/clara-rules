# How to Release

This project is hosted on [Clojars][clojars].  You can see it [here][release-site].

## Requirements

* JDK 11 or newer. The build compiles the Java classes with `javac --release 11`, so the output is Java 11 bytecode on any newer JDK.
* The [Clojure CLI][clojure-cli].
* A Clojars account with deploy rights to `com.github.gateless/clara-rules`.
* A Clojars [deploy token][deploy-token]. Clojars does not accept the account password for a deploy.

## Steps

1. Run `make test` to make sure that the tests pass.
2. Set the version number in `<version>` and `<scm><tag>` in the `pom.xml` file.
3. Run `make clean build`. The build syncs the dependencies in `pom.xml` with `deps.edn`.
4. Commit `pom.xml` and `CHANGELOG.md`, and push the commit to `main`.
5. Use a GitHub [project release][github-release-url] to tag that commit. The tag is the version, for example `1.7.3`. Follow [semver][semantic-versioning].
6. Fetch the tag and check out the tagged commit.
7. Export `CLOJARS_USERNAME` (your Clojars user name) and `CLOJARS_PASSWORD` (your deploy token).
8. Run `make deploy` to deploy the project to Clojars.
9. Update the `pom.xml` in `main` to the next version, and commit the change.

## What `make deploy` checks

The target runs `make clean build` first. Then it runs these checks, and it stops with an error message if one fails:

* `CLOJARS_USERNAME` and `CLOJARS_PASSWORD` are set.
* The git working tree is clean.
* `HEAD` has a git tag equal to the version in `pom.xml`.

The checks run after the build because the build can update `pom.xml`. The clean tree check finds that change.
If it fails, commit `pom.xml` and move the release tag to the new commit.
A missing credential also stops the target only after the build.

[clojars]: https://clojars.org
[release-site]: https://clojars.org/com.github.gateless/clara-rules
[project-url]: https://github.com/gateless/clara-rules/
[semantic-versioning]: http://semver.org/
[github-release-url]: https://help.github.com/articles/creating-releases/
[clojure-cli]: https://clojure.org/guides/install_clojure
[deploy-token]: https://github.com/clojars/clojars-web/wiki/Deploy-Tokens
